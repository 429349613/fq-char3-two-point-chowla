module

public import OddTwin.Certs.EmpiricalDenominatorCoordinates
public import OddTwin.Certs.EmpiricalSplitQuarticTransfer
public import OddTwin.Core.SameDLocalCompletion
public import Mathlib.FieldTheory.Perfect
import Mathlib.Tactic

/-! Actual AdjoinRoot coordinate models for fitted irreducible periods.
The free lower-coefficient box embeds injectively in the residue field.
Affine scales, intercepts, and Frobenius preserve that additive direction
model, permitting use of the genuine linear and quartic energy bounds. -/

@[expose] public section
namespace OddTwin.Certs.Quadrature.OrderedUnion.Empirical.PrimeDenominatorEnergy

open Polynomial Finset OddTwin DenominatorCoordinates
open ConditionalCoordinateEnergy SplitQuarticTransfer
open scoped BigOperators Classical

noncomputable section
variable (F : Type*) [Field F] [Fintype F]

def lowResidueMap (f : ℕ) (P : F[X]) : V F f →+ AdjoinRoot P where
  toFun z := AdjoinRoot.mk P z.val
  map_zero' := by exact map_zero _
  map_add' x y := by exact map_add _ _ _

omit [Fintype F] in
theorem low_residue_map_injective (f : ℕ) (P : F[X]) (hP : P.Monic) (hf : f≤P.natDegree) :
    Function.Injective (lowResidueMap F f P) := by
  intro x y hxy
  have hdiv : P∣x.val-y.val := AdjoinRoot.mk_eq_mk.1 hxy
  have hdeg : (x.val-y.val).degree<P.degree := by
    rw [degree_eq_natDegree hP.ne_zero]
    exact (Polynomial.mem_degreeLT.1 ((V F f).sub_mem x.2 y.2)).trans_le (by exact_mod_cast hf)
  apply Subtype.ext
  apply sub_eq_zero.1
  by_contra hn
  exact hP.not_dvd_of_degree_lt hn hdeg hdiv

/-- Genuine lower-coefficient injection and the actual field coordinate,
without any injection of the whole double denominator box. -/
def primeCoordinateEquiv (n b k : ℕ) (P : F[X]) (hP : P.Monic)
    (D : M F b) (hb : b≤n) (he : P.natDegree+b=n+k) :
    V F k × V F (n-b) ≃ AdjoinRoot P :=
  (sideCoordinateEquiv F n P.natDegree b k D hb he).trans (OddTwin.SameDLocalCompletion.residueEquiv hP)

theorem prime_coordinate_value (n b k : ℕ) (P : F[X]) (hP : P.Monic)
    (D : M F b) (hb : b≤n) (he : P.natDegree+b=n+k) (H : V F k) (z : V F (n-b)) :
    primeCoordinateEquiv F n b k P hP D hb he (H,z) =
      AdjoinRoot.mk P (sideCoordinate F n b k D H z) := by
  change AdjoinRoot.mk P ((sideCoordinateEquiv F n P.natDegree b k D hb he (H,z)).val) = _
  rw [side_coordinate_equiv_value]

theorem prime_coordinate_direction (n b k : ℕ) (P : F[X]) (hP : P.Monic)
    (D : M F b) (hb : b≤n) (he : P.natDegree+b=n+k)
    (H : V F k) (z w : V F (n-b)) :
    primeCoordinateEquiv F n b k P hP D hb he (H,z+w) =
      primeCoordinateEquiv F n b k P hP D hb he (H,z)+lowResidueMap F (n-b) P w := by
  rw [prime_coordinate_value,prime_coordinate_value]
  change AdjoinRoot.mk P (((z.val+w.val)+highSection F n k D.val H)) =
    AdjoinRoot.mk P (z.val+highSection F n k D.val H)+AdjoinRoot.mk P w.val
  simp only [map_add]
  abel

section GenericTransport

variable {H A K : Type*} [Fintype H] [AddGroup A] [Fintype A] [Field K] [Fintype K]

omit [Fintype H] [Fintype A] [Fintype K] in
/-- Additive transport does not alter the actual coordinate fibres,
even when the transport is Frobenius rather than K-linear. -/
theorem transported_coordinate_step (e : H×A ≃ K) (φ : A→+K)
    (u : K ≃+ K) (v : K)
    (hstep : ∀ j x t,e (j,x+t)=e (j,x)+φ t) :
    ∀ j x t,(e.trans (u.toEquiv.trans (Equiv.addRight v))) (j,x+t) =
      (e.trans (u.toEquiv.trans (Equiv.addRight v))) (j,x)+(u.toAddMonoidHom.comp φ) t := by
  intro j x t
  change u (e (j,x+t))+v=(u (e (j,x))+v)+u (φ t)
  rw [hstep,map_add]
  abel

theorem paired_frobenius_coordinate_energy (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
    (h₂ : ringChar K≠2) (e : H×A ≃ K) (φ : A→+K) (hφ : Function.Injective φ)
    (hstep : ∀ j x t,e (j,x+t)=e (j,x)+φ t) (a b : K) (hab : a≠b) :
    (∑ j : H,(coordinateMean e (fun x=>pairedQuadratic a b (x^p)) j)^2)/(Fintype.card H:ℝ) ≤
      3/(Fintype.card A:ℝ)+(2*Real.sqrt (Fintype.card K:ℝ)+1)/(Fintype.card K:ℝ) := by
  let u := (frobeniusEquiv K p).toAddEquiv
  let e' := e.trans (u.toEquiv.trans (Equiv.addRight 0))
  have hE : ∀ j x t,e' (j,x+t)=e' (j,x)+(u.toAddMonoidHom.comp φ) t :=
    transported_coordinate_step e φ u 0 hstep
  have hi : Function.Injective (u.toAddMonoidHom.comp φ) := u.injective.comp hφ
  have hfun (j : H) (x : A) : e' (j, x) = (e (j, x)) ^ p := by
    change (frobeniusEquiv K p) (e (j, x)) + 0 = (e (j, x)) ^ p
    rw [add_zero, frobeniusEquiv_def]
  simpa only [coordinateMean, hfun] using
    paired_quadratic_coordinate_energy_hasse h₂ e' (u.toAddMonoidHom.comp φ) hi hE a b hab

end GenericTransport

section ActualResidueEnergy

variable {P : F[X]} [Fact (Irreducible P)] [Fintype (AdjoinRoot P)]

omit [Fact (Irreducible P)] in
private theorem card_adjoin_root_monic (hP : P.Monic) :
    Fintype.card (AdjoinRoot P)=(Fintype.card F)^P.natDegree :=
  (Fintype.card_congr (OddTwin.SameDLocalCompletion.residueEquiv hP)).symm.trans (card_V F _)

theorem actual_prime_paired_coordinate_energy
    (n b k : ℕ) (hP : P.Monic) (D : M F b) (hb : b≤n) (he : P.natDegree+b=n+k)
    (h₂ : ringChar (AdjoinRoot P)≠2) (a b₀ : AdjoinRoot P) (hab : a≠b₀) :
    (∑ H : V F k,
      ((∑ z : V F (n-b),pairedQuadratic a b₀
        (AdjoinRoot.mk P (sideCoordinate F n b k D H z)))/(Fintype.card F:ℝ)^(n-b))^2)/
      (Fintype.card F:ℝ)^k ≤
    3/(Fintype.card F:ℝ)^(n-b)+
      (2*Real.sqrt ((Fintype.card F:ℝ)^P.natDegree)+1)/(Fintype.card F:ℝ)^P.natDegree := by
  let e := primeCoordinateEquiv F n b k P hP D hb he
  let φ := lowResidueMap F (n-b) P
  have hφ : Function.Injective φ := low_residue_map_injective F _ P hP (by omega)
  have hs : ∀ H z w,e (H,z+w)=e (H,z)+φ w := prime_coordinate_direction F n b k P hP D hb he
  have hh := paired_quadratic_coordinate_energy_hasse h₂ e φ hφ hs a b₀ hab
  simpa only [coordinateMean,e,prime_coordinate_value,card_V,card_adjoin_root_monic F hP,Nat.cast_pow] using hh

theorem actual_prime_linear_coordinate_energy
    (n b k : ℕ) (hP : P.Monic) (D : M F b) (hb : b≤n) (he : P.natDegree+b=n+k)
    (h₂ : ringChar (AdjoinRoot P)≠2) (a b₀ : AdjoinRoot P) (ha : a≠0) :
    (∑ H : V F k,
      ((∑ z : V F (n-b),linearQuadratic a b₀
        (AdjoinRoot.mk P (sideCoordinate F n b k D H z)))/(Fintype.card F:ℝ)^(n-b))^2)/
      (Fintype.card F:ℝ)^k =
    1/(Fintype.card F:ℝ)^(n-b)-1/(Fintype.card F:ℝ)^P.natDegree := by
  let e := primeCoordinateEquiv F n b k P hP D hb he
  let φ := lowResidueMap F (n-b) P
  have hφ : Function.Injective φ := low_residue_map_injective F _ P hP (by omega)
  have hs : ∀ H z w,e (H,z+w)=e (H,z)+φ w := prime_coordinate_direction F n b k P hP D hb he
  have hh := linear_quadratic_coordinate_energy e φ hφ hs a b₀ ha h₂
  simpa only [coordinateMean,e,prime_coordinate_value,card_V,card_adjoin_root_monic F hP,Nat.cast_pow] using hh

end ActualResidueEnergy

end
end OddTwin.Certs.Quadrature.OrderedUnion.Empirical.PrimeDenominatorEnergy

