import ASGauss.Stickelberger

/-!
# Twisted CRT Splitting Helper for Parseval `G_c` (Author: nap)
Splits `∑_{u ∈ V_{2d}} f_u(C₁) · f_{u, ψ_{-1}}(C₂)` across coprime monic `C₁, C₂` of degree `d`.
-/

open scoped BigOperators Polynomial Classical
open Polynomial

namespace ASGauss

noncomputable section

variable {K : Type*} [Field K] [Fintype K]

lemma sum_fChar_crt_twist (ψ₀ : AddChar K ℂ) {d : ℕ} {C₁ C₂ : K[X]}
    (h₁ : C₁.Monic) (h₂ : C₂.Monic) (hcop : IsCoprime C₁ C₂)
    (hd₁ : C₁.natDegree = d) (hd₂ : C₂.natDegree = d) :
    ∑ u : Fin (2 * d) → K,
      fChar ψ₀ (polyOfVec u) C₁ * fChar (twistAddChar ψ₀ (-1)) (polyOfVec u) C₂ =
    (∑ u₁ : Fin d → K, fChar ψ₀ (polyOfVec u₁) C₁) *
      (∑ u₂ : Fin d → K, fChar (twistAddChar ψ₀ (-1)) (polyOfVec u₂) C₂) := by
  have hsplit : ∑ u : Fin (2 * d) → K,
      fChar ψ₀ (polyOfVec u) C₁ * fChar (twistAddChar ψ₀ (-1)) (polyOfVec u) C₂ =
      ∑ u : Fin (d + d) → K,
        fChar ψ₀ (polyOfVec u) C₁ * fChar (twistAddChar ψ₀ (-1)) (polyOfVec u) C₂ := by
    have hcc : ∀ {m n : ℕ} (h : m = n),
        ∑ u : Fin m → K, fChar ψ₀ (polyOfVec u) C₁ * fChar (twistAddChar ψ₀ (-1)) (polyOfVec u) C₂ =
        ∑ u : Fin n → K, fChar ψ₀ (polyOfVec u) C₁ * fChar (twistAddChar ψ₀ (-1)) (polyOfVec u) C₂ :=
      fun h => by subst h; rfl
    exact hcc (by ring)
  rw [hsplit]
  let φ : (Fin (d + d) → K) → (Fin d → K) × (Fin d → K) := fun u =>
    (vecOfPoly d (polyOfVec u %ₘ C₁), vecOfPoly d (polyOfVec u %ₘ C₂))
  have hrec : ∀ (M : K[X]), M.Monic → M.natDegree = d → ∀ w : K[X],
      polyOfVec (vecOfPoly d (w %ₘ M)) = w %ₘ M := fun M hM hMd w => by
    subst hMd; exact polyOfVec_modByMonic hM w
  have hinj : Function.Injective φ := fun u v huv => by
    have hrem : ∀ (M : K[X]), M.Monic → M.natDegree = d →
        vecOfPoly d (polyOfVec u %ₘ M) = vecOfPoly d (polyOfVec v %ₘ M) →
        M ∣ (polyOfVec u - polyOfVec v) := fun M hM hMd hxy => by
      have hm : polyOfVec u %ₘ M = polyOfVec v %ₘ M := by
        rw [← hrec M hM hMd (polyOfVec u), ← hrec M hM hMd (polyOfVec v), hxy]
      rw [← Polynomial.modByMonic_eq_zero_iff_dvd hM, Polynomial.sub_modByMonic, hm, sub_self]
    have hdvd := hcop.mul_dvd (hrem C₁ h₁ hd₁ (congrArg Prod.fst huv))
      (hrem C₂ h₂ hd₂ (congrArg Prod.snd huv))
    have hsub0 : polyOfVec u - polyOfVec v = 0 := by
      by_contra hne
      have hpos : 0 < d + d := by
        by_contra hz; exact hne (by
          rw [polyOfVec_sub]; have : u - v = 0 := funext fun i => (by have := i.isLt; omega : False).elim
          simp [this, polyOfVec_zero])
      have hle := Polynomial.natDegree_le_of_dvd hdvd hne
      rw [h₁.natDegree_mul h₂, hd₁, hd₂] at hle
      have hlt := natDegree_polyOfVec_lt hpos (u - v); rw [← polyOfVec_sub] at hlt; omega
    ext i; simpa [coeff_polyOfVec, i.isLt] using congrArg (fun P : K[X] => P.coeff i.val) (sub_eq_zero.mp hsub0)
  let e' := Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, by simp [pow_add]⟩)
  rw [show ∑ u : Fin (d + d) → K,
      fChar ψ₀ (polyOfVec u) C₁ * fChar (twistAddChar ψ₀ (-1)) (polyOfVec u) C₂ =
      ∑ u : Fin (d + d) → K, fChar ψ₀ (polyOfVec (e' u).1) C₁ * fChar (twistAddChar ψ₀ (-1)) (polyOfVec (e' u).2) C₂ from
    Finset.sum_congr rfl fun u _ => by
      change fChar ψ₀ (polyOfVec u) C₁ * fChar (twistAddChar ψ₀ (-1)) (polyOfVec u) C₂ =
        fChar ψ₀ (polyOfVec (vecOfPoly d (polyOfVec u %ₘ C₁))) C₁ *
        fChar (twistAddChar ψ₀ (-1)) (polyOfVec (vecOfPoly d (polyOfVec u %ₘ C₂))) C₂
      rw [hrec C₁ h₁ hd₁, hrec C₂ h₂ hd₂, fChar_modByMonic ψ₀ _ h₁,
        fChar_modByMonic (twistAddChar ψ₀ (-1)) _ h₂]]
  rw [e'.sum_comp (fun q => fChar ψ₀ (polyOfVec q.1) C₁ * fChar (twistAddChar ψ₀ (-1)) (polyOfVec q.2) C₂),
    Fintype.sum_prod_type, Finset.sum_mul_sum]

end

end ASGauss
