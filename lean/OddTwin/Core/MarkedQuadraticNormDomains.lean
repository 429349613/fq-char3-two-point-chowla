module

public import OddTwin.Core.MarkedSquareFiniteBound
public import OddTwin.Core.ConditionalSmoothingBox
import Mathlib.Tactic

/-!
# Literal marked-row degree domains for the norm count

The anchored input stays in the original monic marked domain. This
implies the precise available width and uniform linear degree caps.
It does not imply off-diagonality or the zero derivative of the
conditioning modulus.
-/

@[expose] public section
open Polynomial
open OddTwin.TwoCopyCollisionCount (movingWronskian)
open OddTwin.TwoCopyWronskian (fixedNumerator)
open OddTwin.MarkedSquareFiniteBound (natDegree_wronskian_le)

namespace OddTwin.MarkedQuadraticNormDomains
noncomputable section
variable {F : Type*} [Field F]

theorem mem_originalShiftBox_of_monic_affine {n : ℕ} (A₀ : M F n)
    {J x : F[X]} (hJ : J≠0)
    (hA : A₀.val+J*x∈M F n) : x∈V F (n-J.natDegree) := by
  have hA₁ : (A₀.val+J*x).degree=(n:WithBot ℕ) := by
    rw [degree_eq_natDegree hA.1.ne_zero,hA.2]
  have hA₀ : A₀.val.degree=(n:WithBot ℕ) := by
    rw [degree_eq_natDegree A₀.property.1.ne_zero,A₀.property.2]
  have hL : (J*x).degree<(n:WithBot ℕ) := by
    have hh := degree_sub_lt_left (hA₁.trans hA₀.symm) hA.1.ne_zero
      (hA.1.leadingCoeff.trans A₀.property.1.leadingCoeff.symm)
    simpa only [add_sub_cancel_left,hA₁] using hh
  exact (OddTwin.ConditionalSmoothingBox.mem_box_mul_iff hJ).mp (Polynomial.mem_degreeLT.mpr hL)

theorem anchored_shiftWidth_of_full_domain {n a : ℕ} {I x₀ : F[X]} (ha : 0<a) (hI : I≠0)
    (hDom : ∀ t : V F a, x₀+I*t.val∈V F n) :
    x₀∈V F n ∧ a+I.natDegree≤n := by
  have hX : x₀∈V F n := by simpa only [Submodule.coe_zero,mul_zero,add_zero] using hDom 0
  let e := a-1
  have hE : e<a := by dsimp [e]; omega
  let t : V F a := ⟨X^e,Polynomial.mem_degreeLT.mpr (by rw [degree_X_pow]; exact_mod_cast hE)⟩
  have h := (V F n).sub_mem (hDom t) hX
  rw [add_sub_cancel_left] at h
  have hk := (natDegree_lt_iff_degree_lt (mul_ne_zero hI (pow_ne_zero _ X_ne_zero))).mpr
    (Polynomial.mem_degreeLT.mp h)
  change (I*X^e).natDegree<n at hk
  rw [natDegree_mul hI (pow_ne_zero _ X_ne_zero),natDegree_X_pow] at hk
  refine ⟨hX,?_⟩
  dsimp [e] at hk
  omega

theorem actual_marked_anchored_domain {n a : ℕ} (A₀ : M F n)
    {J₁ J₂ I x₀ : F[X]} (hJ₁ : J₁.Monic) (hJ₂ : J₂.Monic) (hI : I≠0) (ha : 0<a)
    (hDom : ∀ t : V F a, A₀.val+(J₁*J₂)*(x₀+I*t.val)∈M F n) :
    (∀ t : V F a, x₀+I*t.val∈V F (n-(J₁*J₂).natDegree)) ∧
      x₀∈V F (n-(J₁*J₂).natDegree) ∧ a+I.natDegree≤n-(J₁*J₂).natDegree := by
  have hFree (t : V F a) := mem_originalShiftBox_of_monic_affine A₀ (hJ₁.mul hJ₂).ne_zero (hDom t)
  exact ⟨hFree,anchored_shiftWidth_of_full_domain ha hI hFree⟩

theorem natDegree_le_of_mem_box {n : ℕ} {x : F[X]} (h : x∈V F n) : x.natDegree≤n := by
  by_cases hx : x=0
  · simp only [hx,natDegree_zero,Nat.zero_le]
  · exact ((natDegree_lt_iff_degree_lt hx).mpr (Polynomial.mem_degreeLT.mp h)).le

theorem cofactor_anchor_degree_le {A E J C₀ H : F[X]} {n : ℕ}
    (hJ : J≠0) (hA : A.natDegree≤n) (hE : E.natDegree≤n) (hH : H.natDegree≤n)
    (h : E*A+J*C₀=H) : C₀.natDegree≤2*n := by
  by_cases hC : C₀=0
  · simp [hC]
  · have he : J*C₀=H-E*A := by linear_combination h
    have hn := congrArg natDegree he
    rw [natDegree_mul hJ hC] at hn
    have hE' : (E*A).natDegree≤2*n := natDegree_mul_le.trans (by omega)
    have hH' : (H-E*A).natDegree≤2*n :=
      (natDegree_sub_le _ _).trans (max_le (by omega) hE')
    omega

theorem actual_movingWronskian_degree_cap {D G C₀ x : F[X]} {n : ℕ}
    (hD : D.natDegree≤n) (hG : G.natDegree≤2*n) (hC : C₀.natDegree≤2*n)
    (hx : x.natDegree≤n) : (movingWronskian D G C₀ x).natDegree≤6*n := by
  have hDG : (D*G).natDegree≤3*n := natDegree_mul_le.trans (by omega)
  have hGx : (G*x).natDegree≤3*n := natDegree_mul_le.trans (by omega)
  have hCx : (C₀-G*x).natDegree≤3*n := (natDegree_sub_le _ _).trans (max_le (by omega) hGx)
  exact (natDegree_wronskian_le ..).trans (by omega)

theorem actual_anchored_marked_norm_degree_caps {n a : ℕ} (A₀ : M F n)
    {E₁ E₂ J₁ J₂ C₁ C₂ H D I x₀ : F[X]}
    (hJ₁ : J₁.Monic) (hJ₂ : J₂.Monic) (hJ₁D : J₁.natDegree≤n) (hJ₂D : J₂.natDegree≤n)
    (hE₁ : E₁.natDegree≤n) (hE₂ : E₂.natDegree≤n) (hH : H.natDegree≤n) (hD : D.natDegree≤n)
    (hA₁ : E₁*A₀.val+J₁*C₁=H) (hA₂ : E₂*A₀.val+J₂*C₂=H)
    (hDom : ∀ t : V F a, A₀.val+(J₁*J₂)*(x₀+I*t.val)∈M F n)
    (t : V F a) :
    let G₁ := E₁*J₂
    let G₂ := E₂*J₁
    let x := x₀+I*t.val
    (movingWronskian D G₁ C₁ x).natDegree≤6*n ∧
      (movingWronskian D G₂ C₂ x).natDegree≤6*n ∧
      (fixedNumerator D G₁ G₂ C₁ C₂).natDegree≤10*n := by
  let G₁ := E₁*J₂
  let G₂ := E₂*J₁
  let x := x₀+I*t.val
  have hx : x.natDegree≤n := (natDegree_le_of_mem_box
    (mem_originalShiftBox_of_monic_affine A₀ (hJ₁.mul hJ₂).ne_zero (hDom t))).trans (Nat.sub_le ..)
  have hG₁ : G₁.natDegree≤2*n := natDegree_mul_le.trans (by omega)
  have hG₂ : G₂.natDegree≤2*n := natDegree_mul_le.trans (by omega)
  have hC₁ := cofactor_anchor_degree_le hJ₁.ne_zero A₀.property.2.le hE₁ hH hA₁
  have hC₂ := cofactor_anchor_degree_le hJ₂.ne_zero A₀.property.2.le hE₂ hH hA₂
  have hW₁ := actual_movingWronskian_degree_cap hD hG₁ hC₁ hx
  have hW₂ := actual_movingWronskian_degree_cap hD hG₂ hC₂ hx
  refine ⟨hW₁,hW₂,?_⟩
  rw [← OddTwin.TwoCopyWronskian.wronskians_sub_mul_sq_eq_fixedNumerator D G₁ G₂ C₁ C₂ x]
  have h1 : (movingWronskian D G₁ C₁ x*G₂^2).natDegree≤10*n :=
    natDegree_mul_le.trans (by rw [natDegree_pow]; omega)
  have h2 : (movingWronskian D G₂ C₂ x*G₁^2).natDegree≤10*n :=
    natDegree_mul_le.trans (by rw [natDegree_pow]; omega)
  exact (natDegree_sub_le _ _).trans (max_le h1 h2)

/-- The outer parity factor/cap cannot silently increase the norm
coordinate width beyond the checked input degrees. -/
theorem norm_coords_degree_caps_of_squareParts {n : ℕ} {W₁ W₂ E₁ E₂ H₁ H₂ G₁ G₂ L K₀ : F[X]}
    (h₁ : W₁=E₁*H₁^2) (h₂ : W₂=E₂*H₂^2) (hW₁ : W₁≠0) (hW₂ : W₂≠0)
    (hd₁ : W₁.natDegree≤6*n) (hd₂ : W₂.natDegree≤6*n)
    (hG₁ : G₁.natDegree≤2*n) (hG₂ : G₂.natDegree≤2*n)
    (hL : L∣E₁) (hK : K₀.natDegree≤10*n) :
    (E₂*(G₁*H₂)).natDegree≤14*n ∧
      (L*(G₂*H₁)).natDegree≤14*n ∧ (K₀*E₂).natDegree≤16*n := by
  have hE₁ : E₁≠0 := fun h => hW₁ (by simp [h₁,h])
  have hE₂ : E₂≠0 := fun h => hW₂ (by simp [h₂,h])
  have hH₁ : H₁≠0 := fun h => hW₁ (by simp [h₁,h])
  have hH₂ : H₂≠0 := fun h => hW₂ (by simp [h₂,h])
  rw [h₁,natDegree_mul hE₁ (pow_ne_zero 2 hH₁),natDegree_pow] at hd₁
  rw [h₂,natDegree_mul hE₂ (pow_ne_zero 2 hH₂),natDegree_pow] at hd₂
  have hLd := natDegree_le_of_dvd hL hE₁
  refine ⟨natDegree_mul_le.trans ?_,natDegree_mul_le.trans ?_,natDegree_mul_le.trans (by omega)⟩
  · exact (Nat.add_le_add_left natDegree_mul_le _).trans (by omega)
  · exact (Nat.add_le_add_left natDegree_mul_le _).trans (by omega)

end
end OddTwin.MarkedQuadraticNormDomains
