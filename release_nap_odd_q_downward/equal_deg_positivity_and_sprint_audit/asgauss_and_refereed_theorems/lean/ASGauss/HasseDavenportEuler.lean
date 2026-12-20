import ASGauss.HasseDavenportMain

/-!
# Truncated Euler Product Identity for Quadratic Hasse–Davenport (Author: nap)
Proves `(1 + g X) * ∏_{π ∈ irrLe K N} (1 - f_T(π) X^{deg π}) ≡ 1 (mod X^{N+1})`.
-/

open scoped BigOperators Polynomial PowerSeries Classical
open Polynomial

namespace ASGauss

noncomputable section

variable {K : Type*} [Field K]

lemma exists_monic_irred_factor {F : K[X]} (hF : F.Monic) (hpos : 1 ≤ F.natDegree) :
    ∃ π : K[X], π.Monic ∧ Irreducible π ∧ π ∣ F := by
  have hnu : ¬ IsUnit F := fun hu => by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  obtain ⟨q, hqirr, hqdvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hF.ne_zero
  exact ⟨normalize q, Polynomial.monic_normalize hqirr.ne_zero,
    (normalize_associated q).symm.irreducible hqirr, (normalize_associated q).dvd.trans hqdvd⟩

lemma isCoprime_of_monic_irred_ne {a b : K[X]} (ha : a.Monic) (hb : b.Monic)
    (hai : Irreducible a) (hbi : Irreducible b) (hne : a ≠ b) : IsCoprime a b := by
  have hndvd : ¬ a ∣ b := fun hd =>
    hne (Polynomial.eq_of_monic_of_associated ha hb (hai.associated_of_dvd hbi hd))
  obtain ⟨c, hc⟩ := EuclideanDomain.gcd_dvd_left a b
  have hu : IsUnit (EuclideanDomain.gcd a b) := (hai.isUnit_or_isUnit hc).resolve_right fun ⟨u, hu⟩ => by
    obtain ⟨k, hk⟩ := EuclideanDomain.gcd_dvd_right a b
    exact hndvd ⟨(u⁻¹ : K[X]ˣ) * k, by
      calc b = EuclideanDomain.gcd a b * k := hk
        _ = (EuclideanDomain.gcd a b * ↑u) * (↑u⁻¹ * k) := by simp [mul_assoc]
        _ = a * (↑u⁻¹ * k) := by rw [hu, ← hc]⟩
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  refine ⟨EuclideanDomain.gcdA a b * v, EuclideanDomain.gcdB a b * v, ?_⟩
  calc EuclideanDomain.gcdA a b * v * a + EuclideanDomain.gcdB a b * v * b
      = (a * EuclideanDomain.gcdA a b + b * EuclideanDomain.gcdB a b) * v := by ring
    _ = EuclideanDomain.gcd a b * v := by rw [← EuclideanDomain.gcd_eq_gcd_ab a b]
    _ = 1 := hv

variable [Fintype K]

lemma monic_dvd_iff_subset_pf {N : ℕ} {t : Finset K[X]} (ht : t ⊆ irrLe K N) {F : K[X]} :
    (∏ π ∈ t, π) ∣ F ↔ t ⊆ (irrLe K N).filter (fun π => π ∣ F) := by
  constructor
  · intro hdvd π hπ
    exact Finset.mem_filter.mpr ⟨ht hπ, (Finset.dvd_prod_of_mem _ hπ).trans hdvd⟩
  · intro hsub
    have hpw : (t : Set K[X]).Pairwise IsCoprime := fun a ha b hb hne => by
      have ha' := mem_irrLe.mp (ht ha); have hb' := mem_irrLe.mp (ht hb)
      exact isCoprime_of_monic_irred_ne ha'.1 hb'.1 ha'.2.1 hb'.2.1 hne
    exact Finset.prod_dvd_of_coprime hpw fun π hπ => (Finset.mem_filter.mp (hsub hπ)).2

lemma coeff_S_mul_PN {p : ℕ} [CharP K p] (hp : p ≠ 2) {ψ₀ : AddChar K ℂ} (hψ : ψ₀ ≠ 1)
    (N m : ℕ) (hm : m ≤ N) :
    PowerSeries.coeff m
      ((1 + PowerSeries.C (quadGauss ψ₀) * PowerSeries.X) *
        ∏ π ∈ irrLe K N, (1 - PowerSeries.C (ψ₀ (powSum π 2)) * PowerSeries.X ^ π.natDegree)) =
      PowerSeries.coeff m 1 := by
  set fT : K[X] → ℂ := fun F => ψ₀ (powSum F 2)
  set S : ℂ⟦X⟧ := 1 + PowerSeries.C (quadGauss ψ₀) * PowerSeries.X
  have hS_coeff : ∀ k : ℕ, PowerSeries.coeff k S = ∑ H ∈ monicsFinset (K := K) k, fT H := by
    intro k; rw [sum_monic_fT hp hψ k]
    cases k with
    | zero => simp [S]
    | succ k => cases k <;> simp [S]
  have hfT_prod : ∀ t : Finset K[X], (∀ π ∈ t, π.Monic) →
      ∏ π ∈ t, fT π = fT (∏ π ∈ t, π) := fun t ht => by
    induction t using Finset.induction_on with
    | empty => simp [fT, powSum, polyTr_one]
    | insert π t hπ ih =>
      have hmt := Polynomial.monic_prod_of_monic _ _ fun G hG => ht G (Finset.mem_insert_of_mem hG)
      rw [Finset.prod_insert hπ, Finset.prod_insert hπ,
        ih (fun G hG => ht G (Finset.mem_insert_of_mem hG))]
      simp only [fT, powSum, polyTr_mul (ht π (Finset.mem_insert_self π t)) hmt,
        AddChar.map_add_eq_mul]
  rw [prod_one_sub_expand, Finset.mul_sum, map_sum]
  have hterm : ∀ t ∈ (irrLe K N).powerset,
      PowerSeries.coeff m (S * (PowerSeries.C ((-1 : ℂ) ^ t.card) *
        ∏ π ∈ t, (PowerSeries.C (fT π) * PowerSeries.X ^ π.natDegree))) =
      ∑ F ∈ (monicsFinset (K := K) m).filter (fun F => t ⊆ (irrLe K N).filter (· ∣ F)),
        (-1 : ℂ) ^ t.card * fT F := by
    intro t ht
    have hts : t ⊆ irrLe K N := Finset.mem_powerset.mp ht
    have htm : ∀ π ∈ t, π.Monic := fun π hπ => (mem_irrLe.mp (hts hπ)).1
    set G : K[X] := ∏ π ∈ t, π
    have hGm : G.Monic := Polynomial.monic_prod_of_monic _ _ htm
    have hGd : G.natDegree = ∑ π ∈ t, π.natDegree := Polynomial.natDegree_prod_of_monic _ _ htm
    have hpeq : (∏ π ∈ t, (PowerSeries.C (fT π) * PowerSeries.X ^ π.natDegree)) =
        PowerSeries.C (fT G) * PowerSeries.X ^ G.natDegree := by
      rw [Finset.prod_mul_distrib, ← map_prod, hfT_prod t htm, Finset.prod_pow_eq_pow_sum, hGd]
    rw [hpeq, show S * (PowerSeries.C ((-1 : ℂ) ^ t.card) *
          (PowerSeries.C (fT G) * PowerSeries.X ^ G.natDegree)) =
        PowerSeries.C ((-1 : ℂ) ^ t.card * fT G) * (S * PowerSeries.X ^ G.natDegree) by
      rw [map_mul]; ring, PowerSeries.coeff_C_mul]
    by_cases hle : G.natDegree ≤ m
    · rw [PowerSeries.coeff_mul_X_pow', ite_eq_left hle, hS_coeff, Finset.mul_sum]
      refine Finset.sum_nbij (fun H => H * G) ?_ ?_ ?_ ?_
      · intro H hH; rw [Finset.mem_filter, mem_monicsFinset]
        have ⟨hHm, hHdeg⟩ := mem_monicsFinset.mp hH
        exact ⟨⟨hHm.mul hGm, by rw [hHm.natDegree_mul hGm]; omega⟩,
          (monic_dvd_iff_subset_pf hts).mp (dvd_mul_left G H)⟩
      · intro _ _ _ _ heq; exact mul_right_cancel₀ hGm.ne_zero heq
      · intro F hF; rw [Finset.mem_coe, Finset.mem_filter, mem_monicsFinset] at hF
        have hGdvd := (monic_dvd_iff_subset_pf hts).mpr hF.2
        have hmul : (F /ₘ G) * G = F := by
          have := Polynomial.modByMonic_add_div F G
          rw [(Polynomial.modByMonic_eq_zero_iff_dvd hGm).mpr hGdvd, zero_add, mul_comm] at this
          exact this
        have hqm : (F /ₘ G).Monic := by
          have := congrArg Polynomial.leadingCoeff hmul
          rw [Polynomial.leadingCoeff_mul, hGm.leadingCoeff, mul_one, hF.1.1.leadingCoeff] at this
          exact this
        refine ⟨F /ₘ G, Finset.mem_coe.mpr (mem_monicsFinset.mpr ⟨hqm, ?_⟩), hmul⟩
        have := congrArg Polynomial.natDegree hmul
        rw [hqm.natDegree_mul hGm, hF.1.2] at this; omega
      · intro H _; simp only [fT, powSum, polyTr_mul (mem_monicsFinset.mp ‹_›).1 hGm,
          AddChar.map_add_eq_mul]; ring
    · rw [PowerSeries.coeff_mul_X_pow', ite_eq_right hle, mul_zero]; symm
      refine Finset.sum_eq_zero fun F hF => ?_
      rw [Finset.mem_filter, mem_monicsFinset] at hF
      have hGdvd := (monic_dvd_iff_subset_pf hts).mpr hF.2
      exact absurd (hF.1.2 ▸ Polynomial.natDegree_le_of_dvd hGdvd hF.1.1.ne_zero) hle
  rw [Finset.sum_congr rfl hterm]; simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
  have hinner : ∀ F ∈ monicsFinset (K := K) m,
      ∑ t ∈ (irrLe K N).powerset,
        (if t ⊆ (irrLe K N).filter (· ∣ F) then (-1 : ℂ) ^ t.card * fT F else 0) =
      if m = 0 then 1 else 0 := fun F hF => by
    have ⟨hFm, hFd⟩ := mem_monicsFinset.mp hF
    rw [← Finset.sum_filter, show (irrLe K N).powerset.filter
        (fun t => t ⊆ (irrLe K N).filter (· ∣ F)) = ((irrLe K N).filter (· ∣ F)).powerset by
      ext t; simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h.trans (Finset.filter_subset _ _), h⟩⟩]
    rw [← Finset.sum_mul, sum_powerset_neg_one_pow]
    by_cases hm0 : m = 0
    · subst hm0
      have hF1 : F = 1 := Polynomial.eq_one_of_monic_natDegree_zero hFm hFd
      simp [hF1, fT, powSum, polyTr_one]
      exact fun π hπ hd => (mem_irrLe.mp hπ).2.1.not_isUnit (isUnit_of_dvd_one hd)
    · obtain ⟨π, hπm, hπirr, hπd⟩ := exists_monic_irred_factor hFm (by omega)
      have hmem : π ∈ (irrLe K N).filter (· ∣ F) := Finset.mem_filter.mpr
        ⟨mem_irrLe.mpr ⟨hπm, hπirr,
          (Polynomial.natDegree_le_of_dvd hπd hFm.ne_zero).trans (by omega)⟩, hπd⟩
      simp [hm0, Finset.ne_empty_of_mem hmem]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const]
  by_cases hm0 : m = 0
  · subst hm0
    have hcard : (monicsFinset (K := K) 0).card = 1 := by
      rw [show monicsFinset (K := K) 0 = {1} by
        ext F; simp [mem_monicsFinset, IsMonicDeg]
        exact ⟨fun ⟨h1, h2⟩ => Polynomial.eq_one_of_monic_natDegree_zero h1 h2,
          fun h => h ▸ ⟨monic_one, natDegree_one⟩⟩]; simp
    simp [hcard]
  · simp [hm0, PowerSeries.coeff_one]

end

end ASGauss
