module

public import OddTwin.Core.GlobalDerivativeJets
public import OddTwin.Core.MinimalPrimeStrip
import Mathlib.Tactic

/-!
# Elementary residue gates for the bilateral quadratic norm

Primitive solutions yield a square-root residue. Solutions in the same
residue give integral norm-one quotient coordinates. The coprime and
squarefree moduli have at most two local roots without Hensel's lemma.
-/

@[expose] public section
open scoped BigOperators Classical
open Polynomial Finset
open OddTwin.LocalDerivativeJets

namespace OddTwin.MarkedQuadraticNormResidues
noncomputable section

section Generic

variable {R : Type*} [CommRing R]

/-- In a primitive norm solution the second coordinate is invertible modulo the norm. -/
theorem primitive_norm_coprime {A Δ u v : R} (h : u^2-Δ*v^2=A)
    (hc : IsCoprime u v) : IsCoprime v A := by
  obtain ⟨b,c,hh⟩ := (show IsCoprime v (u^2) from hc.symm.pow_right)
  refine ⟨b+c*Δ*v,c,?_⟩
  linear_combination hh-c*h

/-- A primitive solution gives the actual square-root congruence,
together with the residue linking its coordinates. -/
theorem primitive_norm_sqrt_congruence {A Δ u v : R} (h : u^2-Δ*v^2=A)
    (hc : IsCoprime u v) :
    ∃ r : R, A∣u-r*v ∧ A∣r^2-Δ := by
  let hv := primitive_norm_coprime h hc
  obtain ⟨b,c,hbc⟩ := hv
  let r := b*u
  have hr : A∣u-r*v := by
    refine ⟨c*u,?_⟩
    dsimp only [r]
    linear_combination -u*hbc
  refine ⟨r,hr,?_⟩
  have hD : A∣v^2*(r^2-Δ) := by
    have hh : A∣(u-r*v)*(u+r*v) := dvd_mul_of_dvd_left hr _
    have hA : A∣u^2-Δ*v^2 := h.symm ▸ dvd_refl A
    convert dvd_sub hA hh using 1
    ring
  exact (show IsCoprime A (v^2) from (primitive_norm_coprime h hc).symm.pow_right).dvd_of_dvd_mul_left hD

/-- The numerator of the quotient of two norm elements sharing one
primitive root residue is divisible coordinatewise by their common norm. -/
theorem norm_same_sqrt_congruence {A Δ r u v u' v' : R}
    (hr : A∣r^2-Δ) (hu : A∣u-r*v) (hu' : A∣u'-r*v') :
    A∣u*u'-Δ*(v*v') ∧ A∣v*u'-u*v' := by
  obtain ⟨a,ha⟩ := hr
  obtain ⟨b,hb⟩ := hu
  obtain ⟨c,hc⟩ := hu'
  constructor
  · refine ⟨a*v*v'+b*u'+c*r*v,?_⟩
    linear_combination v*v'*ha+u'*hb+r*v*hc
  · refine ⟨v*c-v'*b,?_⟩
    linear_combination v*hc-v'*hb

/-- The quotient calculation remains integral; the coordinates of
the quotient have norm one. No factorization in a quadratic ring is used. -/
theorem norm_same_sqrt_congruence_unit [IsDomain R] {A Δ r u v u' v' : R}
    (hA : A≠0) (h₁ : u^2-Δ*v^2=A) (h₂ : u'^2-Δ*v'^2=A)
    (hr : A∣r^2-Δ) (hu : A∣u-r*v) (hu' : A∣u'-r*v') :
    ∃ a b : R, u*u'-Δ*(v*v')=A*a ∧ v*u'-u*v'=A*b ∧ a^2-Δ*b^2=1 := by
  obtain ⟨ha,hb⟩ := norm_same_sqrt_congruence hr hu hu'
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  refine ⟨a,b,ha,hb,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hA)
  calc
    A^2*(a^2-Δ*b^2) = (A*a)^2-Δ*(A*b)^2 := by ring
    _ = (u^2-Δ*v^2)*(u'^2-Δ*v'^2) := by rw [← ha,← hb]; ring
    _ = A^2*1 := by rw [h₁,h₂]; ring

end Generic

variable {F : Type*} [Field F]

/-- Two roots modulo a coprime prime power agree up to sign.
At most one linear factor of their difference of squares can be divisible
by the underlying prime. This avoids power-series lifting. -/
theorem sqrt_prime_pow_dvd_sub_or_add {π Δ r s : F[X]} {e : ℕ}
    (hπ : Irreducible π) (hOdd : (2 : F)≠0) (he : 0<e) (hΔ : ¬π∣Δ)
    (hr : π^e∣r^2-Δ) (hs : π^e∣s^2-Δ) :
    π^e∣r-s ∨ π^e∣r+s := by
  have hπp : π∣π^e := dvd_pow_self π he.ne'
  have hNr : ¬π∣r := by
    intro h
    apply hΔ
    have hrr := h.trans (dvd_pow_self r (by decide : 2≠0))
    convert dvd_sub hrr (hπp.trans hr) using 1
    ring
  have hprod : π^e∣(r-s)*(r+s) := by
    convert dvd_sub hr hs using 1
    ring
  by_cases h : π∣r-s
  · have hn : ¬π∣r+s := by
      intro hs'
      have h2 := dvd_add h hs'
      rw [show r-s+(r+s)=(2:F[X])*r by ring] at h2
      rcases hπ.prime.dvd_mul.mp h2 with h2' | h2'
      · have hunit : IsUnit (2:F[X]) := by
          simpa only [map_ofNat] using hOdd.isUnit.map (C : F →+* F[X])
        exact hπ.not_isUnit (isUnit_of_dvd_unit h2' hunit)
      · exact hNr h2'
    have hc : IsCoprime (π^e) (r+s) := (hπ.coprime_iff_not_dvd.mpr hn).pow_left
    exact Or.inl (hc.dvd_of_dvd_mul_right hprod)
  · have hc : IsCoprime (π^e) (r-s) := (hπ.coprime_iff_not_dvd.mpr h).pow_left
    exact Or.inr (hc.dvd_of_dvd_mul_left hprod)

/-- A ramified root of a squarefree polynomial is zero mod π, with
no lift to any exponent ≥2. -/
theorem sqrt_prime_pow_dvd_of_ramified {π Δ r : F[X]} {e : ℕ}
    (hπ : Irreducible π) (he : 0<e) (hΔ : π∣Δ) (hSf : Squarefree Δ)
    (hr : π^e∣r^2-Δ) : π∣r ∧ e=1 := by
  have hπp : π∣π^e := dvd_pow_self π he.ne'
  have hrr : π∣r^2 := by simpa only [sub_add_cancel] using dvd_add (hπp.trans hr) hΔ
  have hR : π∣r := by
    rw [sq] at hrr
    exact (hπ.prime.dvd_mul.mp hrr).elim id id
  refine ⟨hR,?_⟩
  by_contra hn
  have he' : 2≤e := by omega
  have hd := (pow_dvd_pow π he').trans hr
  have hdd := dvd_sub (pow_dvd_pow_of_dvd hR 2) hd
  have hSquare : π*π∣Δ := by simpa only [sub_sub_cancel,pow_two] using hdd
  exact hπ.not_isUnit (hSf π hSquare)

variable [Fintype F]

def squareRootBox (π Δ : F[X]) (e : ℕ) : Finset (V F (π^e).natDegree) :=
  univ.filter (fun r => π^e∣r.val^2-Δ)

theorem squareRootBox_card_le_two {π Δ : F[X]} {e : ℕ}
    (hπ : Irreducible π) (hM : π.Monic) (hOdd : (2 : F)≠0) (he : 0<e)
    (hSf : Squarefree Δ) :
    (squareRootBox π Δ e).card≤2 := by
  let S := squareRootBox π Δ e
  have hmem (x : V F (π^e).natDegree) : x∈S ↔ π^e∣x.val^2-Δ := by simp [S,squareRootBox]
  have hR (x : V F (π^e).natDegree) : x.val %ₘ π^e = x.val :=
    (modByMonic_eq_self_iff (hM.pow e)).mpr (by
      rw [degree_eq_natDegree (hM.pow e).ne_zero]
      exact Polynomial.mem_degreeLT.mp x.property)
  have hEq {x y : V F (π^e).natDegree} (h : π^e∣x.val-y.val) : x=y := by
    apply Subtype.ext
    exact (hR x).symm.trans ((modByMonic_eq_of_dvd_sub (hM.pow e) h).trans (hR y))
  by_cases hΔ : π∣Δ
  · have hsub : S⊆{0} := by
      intro z hz
      obtain ⟨hz',rfl⟩ := sqrt_prime_pow_dvd_of_ramified hπ he hΔ hSf ((hmem z).mp hz)
      rw [mem_singleton]
      apply hEq (y := 0)
      simpa only [pow_one,Submodule.coe_zero,sub_zero] using hz'
    exact (card_le_card hsub).trans (by simp)
  · by_cases hS : S.Nonempty
    · obtain ⟨r,hr⟩ := hS
      have hsub : S⊆{r,-r} := by
        intro z hz
        rcases sqrt_prime_pow_dvd_sub_or_add hπ hOdd he hΔ ((hmem z).mp hz) ((hmem r).mp hr) with hh | hh
        · exact mem_insert.mpr (Or.inl (hEq hh))
        · refine mem_insert.mpr (Or.inr (mem_singleton.mpr (hEq (y := -r) ?_)))
          simpa only [Submodule.coe_neg,sub_neg_eq_add] using hh
      exact (card_le_card hsub).trans (card_insert_le .. |>.trans (by simp))
    · simp [S,Finset.not_nonempty_iff_eq_empty.mp hS]


/-- Exact finite CRT bound: the square-root residue classes for a
squarefree radicand number at most two per distinct prime of any
prime-power modulus, independent of multiplicities. -/
theorem squareRootBox_product_card_le (S : Finset F[X]) (e : F[X] → ℕ) (Δ : F[X])
    (hS : ∀ π∈S, π.Monic ∧ Irreducible π ∧ 0<e π)
    (hOdd : (2 : F)≠0) (hSf : Squarefree Δ) :
    (squareRootBox (∏ π ∈ S, π^e π) Δ 1).card≤2^S.card := by
  let A := ∏ π ∈ S, π^e π
  let R₀ := squareRootBox A Δ 1
  let R₁ (π : ↥S) := squareRootBox π.val Δ (e π.val)
  have hm : A.Monic := monic_prod_of_monic S _ (fun π hπ => (hS π hπ).1.pow _)
  have hRp (x : ↥R₀) : A∣x.val.val^2-Δ := by
    simpa only [R₀,squareRootBox,mem_filter,mem_univ,true_and,pow_one] using x.property
  have hM (π : ↥S) : (π.val^e π.val).Monic := (hS π.val π.property).1.pow _
  let f (x : ↥R₀) (π : ↥S) : ↥(R₁ π) := ⟨residueBox _ (hM π) x.val.val, by
    simp only [R₁,squareRootBox,mem_filter,mem_univ,true_and,residueBox_val]
    let N := π.val^e π.val
    have hπ : N∣A := dvd_prod_of_mem (fun w : F[X] => w^e w) π.property
    have hr := dvd_modByMonic_sub x.val.val N
    have hd : N∣(x.val.val%ₘ N)^2-x.val.val^2 := by
      convert dvd_mul_of_dvd_left hr (x.val.val%ₘ N+x.val.val) using 1
      ring
    convert dvd_add hd (hπ.trans (hRp x)) using 1
    ring⟩
  have hPair : (↑S : Set F[X]).Pairwise (fun π Q => IsCoprime (π^e π) (Q^e Q)) := by
    intro π hπ Q hQ hne
    exact ((OddTwin.GlobalDerivativeJets.isCoprime_of_distinct_monic_irreducibles
      (hS π hπ).1 (hS π hπ).2.1 (hS Q hQ).1 (hS Q hQ).2.1 hne).pow_left).pow_right
  have hinj : Function.Injective f := by
    intro x y he
    have hd (π : F[X]) (hπ : π∈S) : π^e π∣x.val.val-y.val.val := by
      have ee := congrArg (fun z : (π : ↥S) → ↥(R₁ π) => (z ⟨π,hπ⟩).val.val) he
      exact (OddTwin.MinimalPrimeStrip.modByMonic_eq_iff_dvd_sub (hM ⟨π,hπ⟩)).mp ee
    have hD : A∣x.val.val-y.val.val := Finset.prod_dvd_of_coprime hPair hd
    have hc (z : ↥R₀) : z.val.val%ₘ A=z.val.val :=
      (modByMonic_eq_self_iff hm).mpr (by
        rw [degree_eq_natDegree hm.ne_zero]
        simpa only [pow_one] using Polynomial.mem_degreeLT.mp z.val.property)
    exact Subtype.ext (Subtype.ext ((hc x).symm.trans ((modByMonic_eq_of_dvd_sub hm hD).trans (hc y))))
  have hCard := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_pi] at hCard
  simp only [Fintype.card_coe] at hCard
  refine hCard.trans ?_
  calc
    _ ≤ ∏ _π : ↥S, (2:ℕ) := prod_le_prod (fun π _ =>
      squareRootBox_card_le_two (hS π.val π.property).2.1 (hS π.val π.property).1 hOdd
        (hS π.val π.property).2.2 hSf)
    _ = _ := by simp

end
end OddTwin.MarkedQuadraticNormResidues
