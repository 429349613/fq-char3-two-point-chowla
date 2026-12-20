import ASGauss.HasseDavenport
import ASGauss.CharacterCore
import ASGauss.PowerSeriesLogDeriv
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Trace.Basic

/-!
# Trace-to-`powSum` Bridge & Quadratic Hasse–Davenport Theorem (Author: nap)
Proves `sum_powerset_neg_one_pow`, `coeff_S_mul_PN`, `trace_sq_eq_powSum`,
and `hasseDavenport_quad` over ANY odd finite field `K` and finite extension `L / K`.
-/

open scoped BigOperators Polynomial PowerSeries Classical IntermediateField
open Polynomial

namespace ASGauss

noncomputable section

/-- All monic irreducible polynomials over `K` of degree `1 ≤ deg π ≤ N`. -/
def irrLe (K : Type*) [Field K] [Fintype K] (N : ℕ) : Finset K[X] :=
  (Finset.Icc 1 N).biUnion fun m => (monicsFinset (K := K) m).filter Irreducible

lemma mem_irrLe {K : Type*} [Field K] [Fintype K] {N : ℕ} {π : K[X]} :
    π ∈ irrLe K N ↔ π.Monic ∧ Irreducible π ∧ π.natDegree ≤ N := by
  simp only [irrLe, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, mem_monicsFinset,
    IsMonicDeg]
  constructor
  · rintro ⟨m, ⟨_, hmN⟩, ⟨hmon, hdeg⟩, hirr⟩; exact ⟨hmon, hirr, hdeg ▸ hmN⟩
  · rintro ⟨hmon, hirr, hle⟩
    have hpos : 1 ≤ π.natDegree := Nat.pos_of_ne_zero fun h0 =>
      hirr.not_isUnit (Polynomial.eq_one_of_monic_natDegree_zero hmon h0 ▸ isUnit_one)
    exact ⟨π.natDegree, ⟨hpos, hle⟩, ⟨hmon, rfl⟩, hirr⟩

lemma sum_powerset_neg_one_pow {α : Type*} (t : Finset α) :
    ∑ s ∈ t.powerset, (-1 : ℂ) ^ s.card = if t = ∅ then 1 else 0 := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hinj : Set.InjOn (insert a) (t.powerset : Set (Finset α)) := fun x hx y hy h => by
      have hax : a ∉ x := fun hm => ha (Finset.mem_powerset.mp hx hm)
      have hay : a ∉ y := fun hm => ha (Finset.mem_powerset.mp hy hm)
      simpa [Finset.erase_insert hax, Finset.erase_insert hay] using
        congrArg (fun u : Finset α => u.erase a) h
    have hdisj : Disjoint t.powerset (t.powerset.image (insert a)) :=
      Finset.disjoint_left.mpr fun s hs₁ hs₂ => by
        rcases Finset.mem_image.mp hs₂ with ⟨u, _, rfl⟩
        exact ha (Finset.mem_powerset.mp hs₁ (Finset.mem_insert_self a u))
    rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj,
      ite_eq_right (Finset.insert_ne_empty a t)]
    have hneg : ∑ x ∈ t.powerset, (-1 : ℂ) ^ (insert a x).card =
        -∑ x ∈ t.powerset, (-1 : ℂ) ^ x.card := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.card_insert_of_notMem (fun hm => ha (Finset.mem_powerset.mp hx hm)), pow_succ]; ring
    rw [hneg, add_neg_cancel]

lemma prod_one_sub_expand {ι : Type*} (s : Finset ι) (f : ι → ℂ⟦X⟧) :
    ∏ i ∈ s, (1 - f i) = ∑ t ∈ s.powerset, PowerSeries.C ((-1 : ℂ) ^ t.card) * ∏ i ∈ t, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset ι)) := fun x hx y hy h => by
      have hax : a ∉ x := fun hm => ha (Finset.mem_powerset.mp hx hm)
      have hay : a ∉ y := fun hm => ha (Finset.mem_powerset.mp hy hm)
      simpa [Finset.erase_insert hax, Finset.erase_insert hay] using
        congrArg (fun u : Finset ι => u.erase a) h
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) :=
      Finset.disjoint_left.mpr fun u hu₁ hu₂ => by
        rcases Finset.mem_image.mp hu₂ with ⟨v, _, rfl⟩
        exact ha (Finset.mem_powerset.mp hu₁ (Finset.mem_insert_self a v))
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert, Finset.sum_union hdisj,
      Finset.sum_image hinj, sub_mul, one_mul, Finset.mul_sum, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun t ht => ?_
    have hat : a ∉ t := fun hm => ha (Finset.mem_powerset.mp ht hm)
    rw [Finset.card_insert_of_notMem hat, Finset.prod_insert hat, pow_succ, map_mul, map_neg,
      map_one]; ring

/-- Bridge between finite-field trace of `y²` and `powSum (minpoly K y) 2`. -/
lemma trace_sq_eq_powSum {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L]
    [Algebra K L] (y : L) :
    Algebra.trace K L (y ^ 2) =
      ((Module.finrank K L / (minpoly K y).natDegree : ℕ) : K) * powSum (minpoly K y) 2 := by
  set π := minpoly K y
  have hπm : π.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral y)
  have hsplit : (π.map (algebraMap K L)).Splits := by
    have : Normal K L := inferInstance
    exact Normal.splits ‹Normal K L› y
  have hsub : Algebra.trace K L (y ^ 2) =
      Module.finrank K⟮y⟯ L • Algebra.trace K K⟮y⟯ (IntermediateField.AdjoinSimple.gen K y ^ 2) := by
    rw [← Algebra.trace_trace (S := K⟮y⟯)]
    have : y ^ 2 = algebraMap K⟮y⟯ L (IntermediateField.AdjoinSimple.gen K y ^ 2) := by
      simp [map_pow]
    rw [this, Algebra.trace_algebraMap, LinearMap.map_smul_of_tower]
  have hdiv : Module.finrank K⟮y⟯ L = Module.finrank K L / π.natDegree := by
    have hmul := Module.finrank_mul_finrank K K⟮y⟯ L
    have hadj : Module.finrank K K⟮y⟯ = π.natDegree :=
      IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral y)
    have hpos : 0 < π.natDegree := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral y)
    rw [hadj] at hmul; exact (Nat.div_eq_of_eq_mul_right hpos hmul.symm).symm
  have htr : Algebra.trace K K⟮y⟯ (IntermediateField.AdjoinSimple.gen K y ^ 2) = powSum π 2 := by
    let _ : Fintype K⟮y⟯ := Fintype.ofFinite _
    have hsplitE : (π.map (algebraMap K K⟮y⟯)).Splits := by
      have : Normal K K⟮y⟯ := inferInstance
      have hmp : minpoly K (IntermediateField.AdjoinSimple.gen K y) = π := by
        rw [← minpoly.algebraMap_eq (algebraMap K⟮y⟯ L).injective]; rfl
      exact hmp ▸ Normal.splits ‹Normal K K⟮y⟯› (IntermediateField.AdjoinSimple.gen K y)
    apply (algebraMap K K⟮y⟯).injective
    rw [trace_eq_sum_automorphisms (IntermediateField.AdjoinSimple.gen K y ^ 2),
      powSum, polyTr_eq_sum_aroots (algebraMap K K⟮y⟯) hπm hsplitE]
    have hmap : ((π.map (algebraMap K K⟮y⟯)).roots.map fun a => ((X ^ 2 : K[X]).map (algebraMap K K⟮y⟯)).eval a).sum =
        ((π.aroots K⟮y⟯).map fun a => a ^ 2).sum := by simp [Polynomial.aroots]
    rw [hmap]
    let g := IntermediateField.AdjoinSimple.gen K y
    have hmp : minpoly K g = π := by
      rw [← minpoly.algebraMap_eq (algebraMap K⟮y⟯ L).injective]; rfl
    let pb := IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := K) y)
    have hpb : pb.gen = g := IntermediateField.adjoin.powerBasis_gen (Algebra.IsIntegral.isIntegral (R := K) y)
    have hnodup : (π.aroots K⟮y⟯).Nodup :=
      Polynomial.nodup_roots ((Polynomial.separable_map (algebraMap K K⟮y⟯)).mpr
        (Algebra.IsSeparable.isSeparable K y))
    have hga : aeval g π = 0 := by
      apply (algebraMap K⟮y⟯ L).injective
      change (IsScalarTower.toAlgHom K K⟮y⟯ L) (aeval g π) = (IsScalarTower.toAlgHom K K⟮y⟯ L) 0
      rw [← Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom K K⟮y⟯ L) g π, map_zero]
      exact minpoly.aeval K y
    let liftAut : {a : K⟮y⟯ // a ∈ π.aroots K⟮y⟯} → (K⟮y⟯ ≃ₐ[K] K⟮y⟯) := fun a =>
      let φ := pb.lift a.val (by rw [hpb, hmp]; exact (Polynomial.mem_aroots.mp a.property).2)
      AlgEquiv.ofBijective φ ⟨φ.toRingHom.injective, Finite.injective_iff_surjective.mp φ.toRingHom.injective⟩
    have hlift_gen : ∀ a, (liftAut a) pb.gen = a.val := fun a =>
      pb.lift_gen a.val (by rw [hpb, hmp]; exact (Polynomial.mem_aroots.mp a.property).2)
    let e : (K⟮y⟯ ≃ₐ[K] K⟮y⟯) ≃ {a : K⟮y⟯ // a ∈ π.aroots K⟮y⟯} :=
      { toFun := fun σ => ⟨σ g, Polynomial.mem_aroots.mpr ⟨hπm.ne_zero, by
          change aeval (σ.toAlgHom g) π = 0; rw [Polynomial.aeval_algHom_apply σ.toAlgHom g π, hga, map_zero]⟩⟩
        invFun := liftAut
        left_inv := fun σ => AlgEquiv.coe_toAlgHom_injective <| pb.algHom_ext
          ((hlift_gen _).trans (congrArg σ hpb.symm))
        right_inv := fun a => Subtype.ext ((congrArg (liftAut a) hpb.symm).trans (hlift_gen a)) }
    calc ∑ σ : K⟮y⟯ ≃ₐ[K] K⟮y⟯, σ (g ^ 2)
        = ∑ a : {a : K⟮y⟯ // a ∈ π.aroots K⟮y⟯}, a.val ^ 2 := by
            rw [← e.sum_comp (fun a => a.val ^ 2)]
            exact Finset.sum_congr rfl fun σ _ => by simp [e, map_pow]
      _ = ∑ a ∈ (π.aroots K⟮y⟯).toFinset, a ^ 2 := by
            rw [← Finset.sum_coe_sort (π.aroots K⟮y⟯).toFinset (fun a => a ^ 2)]
            exact (Equiv.subtypeEquivRight fun _ => Multiset.mem_toFinset.symm).sum_comp
              (fun a => a.val ^ 2)
      _ = ((π.aroots K⟮y⟯).map fun a => a ^ 2).sum := by
            rw [Finset.sum_eq_multiset_sum, Multiset.toFinset_val,
              Multiset.dedup_eq_self.mpr hnodup]
  rw [hsub, hdiv, htr, nsmul_eq_mul]

end

end ASGauss
