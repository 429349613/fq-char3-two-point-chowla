import ASGauss.Defs

/-!
# Residue-at-Infinity Algebra & Additive Trace Homomorphism (Author: nap)
Proves `resInf` linearity, cancellation `resInf (A * G) (F * G) = resInf A F`,
base-change invariance `resInf_map`, and exact log-derivative trace additivity
`polyTr (F₁ * F₂) P = polyTr F₁ P + polyTr F₂ P` for ALL monic `F₁, F₂`.
-/

open scoped BigOperators Polynomial Classical
open Polynomial

namespace ASGauss

noncomputable section

variable {K : Type*} [Field K]

lemma modByMonic_idem (P F : K[X]) (hF : F.Monic) : (P %ₘ F) %ₘ F = P %ₘ F :=
  Polynomial.modByMonic_eq_of_dvd_sub hF (by
    have := Polynomial.dvd_modByMonic_sub P F; exact this)

lemma resInf_add (P₁ P₂ F : K[X]) : resInf (P₁ + P₂) F = resInf P₁ F + resInf P₂ F := by
  unfold resInf
  split_ifs with h
  · simp
  · rw [Polynomial.add_modByMonic, coeff_add]

lemma resInf_zero (F : K[X]) : resInf 0 F = 0 := by
  unfold resInf; split_ifs <;> simp

lemma resInf_smul (a : K) (P F : K[X]) : resInf (C a * P) F = a * resInf P F := by
  unfold resInf
  split_ifs with h
  · simp
  · rw [show C a * P = a • P by exact (Polynomial.smul_eq_C_mul a).symm,
      Polynomial.smul_modByMonic, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]

lemma resInf_modByMonic (P F : K[X]) (hF : F.Monic) : resInf (P %ₘ F) F = resInf P F := by
  unfold resInf; split_ifs with h
  · simp
  · rw [modByMonic_idem P F hF]

lemma resInf_eq_zero_of_natDegree_lt {P F : K[X]} (hF : F.Monic)
    (hdeg : P.natDegree + 1 < F.natDegree) : resInf P F = 0 := by
  unfold resInf
  split_ifs with h
  · rfl
  · have hlt : P.degree < F.degree := by
      rw [Polynomial.degree_eq_natDegree hF.ne_zero]
      by_cases hP : P = 0
      · simp [hP]
      · rw [Polynomial.degree_eq_natDegree hP]; exact_mod_cast (by omega : P.natDegree < F.natDegree)
    rw [(Polynomial.modByMonic_eq_self_iff hF).mpr hlt]
    exact coeff_eq_zero_of_natDegree_lt (by omega)

lemma resInf_eq_coeff_of_degree_lt {P F : K[X]} (hF : F.Monic) (hdeg : F.natDegree ≠ 0)
    (hlt : P.degree < F.degree) : resInf P F = P.coeff (F.natDegree - 1) := by
  unfold resInf
  simp only [hdeg, ↓reduceIte, (Polynomial.modByMonic_eq_self_iff hF).mpr hlt]

lemma resInf_mul_right {A F G : K[X]} (hF : F.Monic) (hG : G.Monic) :
    resInf (A * G) (F * G) = resInf A F := by
  unfold resInf
  have hFG : (F * G).Monic := hF.mul hG
  have hdegFG : (F * G).natDegree = F.natDegree + G.natDegree := hF.natDegree_mul hG
  by_cases hFd : F.natDegree = 0
  · have hF1 : F = 1 := Polynomial.eq_one_of_monic_natDegree_zero hF hFd
    subst hF1
    simp only [one_mul, hFd, ↓reduceIte]
    split_ifs with hGd
    · rfl
    · rw [Polynomial.mul_self_modByMonic hG, coeff_zero]
  · have hFGd : (F * G).natDegree ≠ 0 := by omega
    have hdiv : A * G %ₘ (F * G) = (A %ₘ F) * G := by
      have hcongr : A * G %ₘ (F * G) = ((A %ₘ F) * G) %ₘ (F * G) :=
        Polynomial.modByMonic_eq_of_dvd_sub hFG ⟨A /ₘ F, by
          have h := Polynomial.modByMonic_add_div A F; linear_combination -G * h⟩
      rw [hcongr]
      refine (Polynomial.modByMonic_eq_self_iff hFG).mpr ?_
      by_cases hR : A %ₘ F = 0
      · rw [hR, zero_mul, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hFG.ne_zero]
        exact WithBot.bot_lt_coe _
      · have hlt : (A %ₘ F).degree < F.degree := Polynomial.degree_modByMonic_lt A hF
        rw [Polynomial.degree_mul, Polynomial.degree_mul]
        exact WithBot.add_lt_add_right (Polynomial.degree_ne_bot.mpr hG.ne_zero) hlt
    simp only [hFd, hFGd, ↓reduceIte, hdiv]
    rw [show (F * G).natDegree - 1 = (F.natDegree - 1) + G.natDegree by omega]
    by_cases hR : A %ₘ F = 0
    · simp [hR]
    · have hRd : (A %ₘ F).natDegree < F.natDegree :=
        Polynomial.natDegree_modByMonic_lt A hF (fun hF1 => hFd (by simp [hF1]))
      rw [Polynomial.coeff_mul,
        Finset.sum_eq_single_of_mem (F.natDegree - 1, G.natDegree) (Finset.mem_antidiagonal.mpr rfl)]
      · simp [Polynomial.coeff_natDegree, hG.leadingCoeff]
      · intro p hp hne
        have hsum : p.1 + p.2 = F.natDegree - 1 + G.natDegree :=
          Finset.mem_antidiagonal.mp hp
        by_cases h1 : p.1 > F.natDegree - 1
        · rw [coeff_eq_zero_of_natDegree_lt (by omega : (A %ₘ F).natDegree < p.1), zero_mul]
        · have hne1 : p.1 ≠ F.natDegree - 1 := fun he => hne (Prod.ext he (by omega))
          have h2 : p.2 > G.natDegree := by omega
          rw [coeff_eq_zero_of_natDegree_lt h2, mul_zero]

lemma resInf_map {L : Type*} [Field L] (φ : K →+* L) {P F : K[X]} (hF : F.Monic) :
    φ (resInf P F) = resInf (P.map φ) (F.map φ) := by
  unfold resInf
  rw [hF.natDegree_map φ]
  split_ifs with h
  · simp
  · rw [← Polynomial.map_modByMonic φ hF, Polynomial.coeff_map]

lemma polyTr_one (P : K[X]) : polyTr 1 P = 0 := by simp [polyTr, resInf]

lemma polyTr_add (F P₁ P₂ : K[X]) : polyTr F (P₁ + P₂) = polyTr F P₁ + polyTr F P₂ := by
  unfold polyTr; rw [add_mul, resInf_add]

lemma polyTr_smul (a : K) (F P : K[X]) : polyTr F (C a * P) = a * polyTr F P := by
  unfold polyTr; rw [mul_assoc, resInf_smul]

lemma polyTr_zero (F : K[X]) : polyTr F 0 = 0 := by simp [polyTr, resInf_zero]

lemma polyTr_mul {F₁ F₂ : K[X]} (h₁ : F₁.Monic) (h₂ : F₂.Monic) (P : K[X]) :
    polyTr (F₁ * F₂) P = polyTr F₁ P + polyTr F₂ P := by
  unfold polyTr
  rw [Polynomial.derivative_mul]
  rw [show P * (F₁.derivative * F₂ + F₁ * F₂.derivative) =
      (P * F₁.derivative) * F₂ + (P * F₂.derivative) * F₁ by ring]
  rw [resInf_add, resInf_mul_right h₁ h₂, mul_comm F₁ F₂, resInf_mul_right h₂ h₁]

lemma polyTr_pow {F : K[X]} (hF : F.Monic) (e : ℕ) (P : K[X]) :
    polyTr (F ^ e) P = (e : K) * polyTr F P := by
  induction e with
  | zero => simp [polyTr_one]
  | succ n ih => rw [pow_succ, polyTr_mul (hF.pow n) hF, ih, Nat.cast_succ]; ring

lemma polyTr_modByMonic {F : K[X]} (hF : F.Monic) (P : K[X]) : polyTr F (P %ₘ F) = polyTr F P := by
  unfold polyTr resInf
  split_ifs with h
  · rfl
  · rw [Polynomial.modByMonic_eq_of_dvd_sub hF (by
      have := Polynomial.dvd_modByMonic_sub P F
      simpa [sub_mul] using dvd_mul_of_dvd_left this F.derivative)]

lemma polyTr_linear (a : K) (P : K[X]) : polyTr (X - C a) P = P.eval a := by
  unfold polyTr resInf
  have hdeg : (X - C a).natDegree = 1 := Polynomial.natDegree_X_sub_C a
  simp only [hdeg, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, Nat.sub_self,
    Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one]
  rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, coeff_C_zero]

lemma polyTr_map {L : Type*} [Field L] (φ : K →+* L) {F : K[X]} (hF : F.Monic) (P : K[X]) :
    φ (polyTr F P) = polyTr (F.map φ) (P.map φ) := by
  unfold polyTr; rw [resInf_map φ hF, Polynomial.map_mul, Polynomial.derivative_map]

end

end ASGauss
