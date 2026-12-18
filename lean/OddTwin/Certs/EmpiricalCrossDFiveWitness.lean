module

public import OddTwin.Certs.EmpiricalPencilMoment
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic

/-! Kernel-checked finite obstruction to an exact degree-only
conditional mass for the original signed marks. -/

@[expose] public section

namespace OddTwin.Certs.Quadrature.OrderedUnion.Empirical.CrossDFiveWitness

open Polynomial Finset OddTwin MarkEnergy PencilMoment MinimalPrimeStrip
open scoped BigOperators

abbrev F5 := ZMod 5

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

noncomputable def line (r : F5) : F5[X] := X-C r
noncomputable def quad (a b : F5) : F5[X] := X^2+(C a*X+C b)
noncomputable def cubic (a b c : F5) : F5[X] := X^3+(C a*X^2+(C b*X+C c))

theorem quad_monic_degree (a b : F5) : (quad a b).Monic ∧ (quad a b).natDegree=2 := by
  have h : (C a*X+C b).degree < (X^2 : F5[X]).degree := by
    rw [degree_X_pow]
    exact degree_linear_lt
  exact ⟨(monic_X_pow 2).add_of_left h,by
    unfold quad
    rw [natDegree_add_eq_left_of_degree_lt h,natDegree_X_pow]⟩

private theorem cubic_monic_degree (a b c : F5) : (cubic a b c).Monic ∧ (cubic a b c).natDegree=3 := by
  have h₁ : (C a*X^2).degree ≤ (2 : WithBot ℕ) := by
    calc
      _ ≤ (C a).degree + (X^2 : F5[X]).degree := degree_mul_le _ _
      _ ≤ _ := by rw [degree_X_pow]; simpa using add_le_add_left (degree_C_le (a:=a)) (2 : WithBot ℕ)
  have h₂ : (C b*X+C c).degree ≤ (2 : WithBot ℕ) :=
    (degree_linear_le (a:=b) (b:=c)).trans (by norm_num)
  have h : (C a*X^2+(C b*X+C c)).degree < (X^3 : F5[X]).degree := by
    rw [degree_X_pow]
    exact ((degree_add_le _ _).trans (max_le h₁ h₂)).trans_lt (by norm_num)
  exact ⟨(monic_X_pow 3).add_of_left h,by
    unfold cubic
    rw [natDegree_add_eq_left_of_degree_lt h,natDegree_X_pow]⟩

private theorem quad_irreducible (a b : F5) (h : ∀ r : F5, r^2+a*r+b≠0) :
    Irreducible (quad a b) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [(quad_monic_degree a b).2]; decide
  · intro r
    simpa [Polynomial.IsRoot,quad,add_assoc] using h r

private theorem cubic_sf_of_test (a b c : F5)
    (ht : ∀ r : F5,r^3+(a*r^2+(b*r+c))=0 → 3*r^2+(2*a*r+b)≠0) :
    Squarefree (cubic a b c) := by
  intro D hd
  by_contra hD
  obtain ⟨p,hpm,hpi,hpd⟩ := D.exists_monic_irreducible_factor hD
  have hh := (mul_dvd_mul hpd hpd).trans hd
  have hdeg := natDegree_le_of_dvd hh (cubic_monic_degree a b c).1.ne_zero
  rw [hpm.natDegree_mul hpm,(cubic_monic_degree a b c).2] at hdeg
  have hp0 : p.natDegree≠0 := by
    intro h
    exact hpi.not_isUnit ((eq_one_of_monic_natDegree_zero hpm h).symm ▸ isUnit_one)
  have hp1 : p.natDegree=1 := by omega
  let r := -p.coeff 0
  have he : p=X-C r := by rw [hpm.eq_X_add_C hp1]; simp [r]
  rw [he] at hh
  obtain ⟨w,hw⟩ := hh
  have hz₁ : (cubic a b c).eval r=0 := by rw [hw]; simp
  have hz₂ : (cubic a b c).derivative.eval r=0 := by
    rw [hw]
    simp [derivative_mul]
  have hder : (cubic a b c).derivative =
      C (3:F5)*X^2+(C (2*a)*X+C b) := by
    simp only [cubic,derivative_add,derivative_X_pow,derivative_C_mul,derivative_X,derivative_C,
      Nat.reduceSub,Nat.cast_ofNat,pow_one,mul_one,add_zero,map_mul]
    ring
  apply ht r (by simpa [cubic] using hz₁)
  simpa only [hder,eval_add,eval_mul,eval_C,eval_pow,eval_X] using hz₂

/-- A monic quadratic over F5 has Möbius value -1 if it has no root.
If squarefree and split into two distinct linears the value is +1. -/
private theorem squarefree_quad_moebius (a b : F5) (hs : Squarefree (quad a b)) :
    moebius F5 (quad a b) =
      if (∃ s : F5,s^2+a*s+b=0) then (1:ℤ) else -1 := by
  classical
  by_cases h : ∃ s : F5,s^2+a*s+b=0
  · obtain ⟨s,hroot⟩ := h
    have he : quad a b = line s * line (-(a+s)) := by
      have hb : b=-(s^2+a*s) := by linear_combination hroot
      rw [hb]
      unfold quad line
      simp only [map_neg,map_add,map_mul,map_pow]
      ring
    have hs' : IsRelPrime (line s) (line (-(a+s))) := (squarefree_mul_iff.1 (he ▸ hs)).1
    have hm (z : F5) : UniqueFactorizationMonoid.moebius (line z) = -1 :=
      (irreducible_X_sub_C z).moebius_eq
    rw [ite_eq_left ⟨s,hroot⟩,moebius,he,hs'.moebius_mul,hm,hm]
    norm_num
  · rw [ite_eq_right h,moebius]
    exact (quad_irreducible a b (fun r hr=>h ⟨r,hr⟩)).moebius_eq

/-- Exact polynomial division by the original degree-one left mark. -/
private theorem cubic_div_linear_of_root (a b c r : F5)
    (hr : r^3+(a*r^2+(b*r+c))=0) :
    cubic a b c = line r*quad (a+r) (b+a*r+r^2) := by
  have hc : c=-(r^3+(a*r^2+b*r)) := by linear_combination hr
  rw [hc]
  unfold cubic line quad
  simp only [map_neg,map_add,map_mul,map_pow]
  ring

/-- Kernel-computable left signed coefficient with the degree-one
weight removed. The two sign possibilities for the quadratic
complement are decided by roots in F5. -/
def leftSignTable (a b c : F5) : ℤ :=
  ∑ r : F5, if r^3+(a*r^2+(b*r+c))=0 then
    if ∃ s : F5,s^2+(a+r)*s+(b+a*r+r^2)=0 then 1 else -1 else 0

open scoped Classical in
/-- This finite table is exactly the actual signed degree-one left
mark sum at a squarefree cubic, before the common degree weight 1/3. -/
theorem left_sign_table_correct (a b c : F5) (hs : Squarefree (cubic a b c)) :
    (∑ r : F5, if line r∣cubic a b c then moebius F5 (cubic a b c /ₘ line r) else 0) =
        leftSignTable a b c := by
  classical
  unfold leftSignTable
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have hd : line r∣cubic a b c ↔ r^3+(a*r^2+(b*r+c))=0 := by
    rw [line,dvd_iff_isRoot]
    simp [Polynomial.IsRoot,cubic]
  by_cases hr : r^3+(a*r^2+(b*r+c))=0
  · have he := cubic_div_linear_of_root a b c r hr
    have hq := (squarefree_mul_iff.1 (he ▸ hs)).2.2
    rw [ite_eq_left (hd.2 hr),ite_eq_left hr,he]
    unfold line
    rw [mul_divByMonic_cancel_left _ (monic_X_sub_C r)]
    exact squarefree_quad_moebius (a+r) (b+a*r+r^2) hq
  · rw [ite_eq_right (fun h=>hr (hd.1 h)),ite_eq_right hr]

/-- The two tested right complements are irreducible: this gives
the same degree type and the same actual right sign -1. -/
theorem tested_right_complements_irreducible :
    Irreducible (quad 1 1) ∧ Irreducible (quad 2 4) := by
  exact ⟨quad_irreducible 1 1 (by decide),quad_irreducible 2 4 (by decide)⟩

noncomputable def actualLeft (u v j : F5) : F5[X] := cubic (u+j) (v+u*j-1) (v*j)

private theorem actualLeft_add_shift (u v j : F5) :
    actualLeft u v j+X=quad u v*(X+C j) := by
  unfold actualLeft quad cubic
  simp only [map_add,map_mul,map_sub,map_one]
  ring

/-- This is an exact small finite kernel evaluation, not native evaluation.
Every nonzero linear-mark parameter in either case gives squarefree X. -/
theorem tested_left_samples_squarefree :
    (∀ j : F5,j≠0 → Squarefree (actualLeft 1 1 j)) ∧
    (∀ j : F5,j≠0 → Squarefree (actualLeft 2 4 j)) := by
  have h₁ : ∀ j : F5,j≠0 → ∀ r : F5,
      r^3+((1+j)*r^2+((1+1*j-1)*r+1*j))=0 →
        3*r^2+(2*(1+j)*r+(1+1*j-1))≠0 := by decide
  have h₂ : ∀ j : F5,j≠0 → ∀ r : F5,
      r^3+((2+j)*r^2+((4+2*j-1)*r+4*j))=0 →
        3*r^2+(2*(2+j)*r+(4+2*j-1))≠0 := by decide
  exact ⟨fun j hj=>cubic_sf_of_test _ _ _ (h₁ j hj),fun j hj=>cubic_sf_of_test _ _ _ (h₂ j hj)⟩

/-- Integer original left signs in each degree bucket. These are
complete degree-one mark sums, not assigned test signs. -/
theorem tested_exact_left_sign_sums :
    (∑ j : F5, if j=0 then 0 else leftSignTable (1+j) (1+1*j-1) (1*j)) = -3 ∧
    (∑ j : F5, if j=0 then 0 else leftSignTable (2+j) (4+2*j-1) (4*j)) = 2 := by decide

section GenuineRows

open scoped Classical

theorem rough_zero_from_monic (n : ℕ) (P : F5[X]) (hp : P ∈ M F5 n)
    (hs : Squarefree P) : P ∈ Rough F5 n 0 := by
  refine ⟨hp,hs,?_⟩
  intro p hh _
  by_contra h
  have hp0 : p.natDegree=0 := Nat.eq_zero_of_not_pos h
  have he := eq_one_of_monic_natDegree_zero hh.1 hp0
  exact hh.2.not_isUnit (he.symm ▸ isUnit_one)

private theorem right_prod_squarefree (u v j : F5) (hD : Irreducible (quad u v)) :
    Squarefree (quad u v*(X+C j)) := by
  have hJ : Irreducible ((X:F5[X])+C j) := irreducible_of_degree_eq_one (degree_X_add_C _)
  have hcop : IsCoprime (quad u v) (X+C j) := hD.coprime_iff_not_dvd.2 (by
    intro hc
    have he := natDegree_le_of_dvd hc (monic_X_add_C j).ne_zero
    rw [(quad_monic_degree u v).2,natDegree_X_add_C] at he
    omega)
  exact squarefree_mul_iff.2 ⟨isRelPrime_iff_isCoprime.2 hcop,hD.squarefree,hJ.squarefree⟩

private theorem witness_cross_squarefree (u v j : F5) (hv : v≠0) (hj : j≠0)
    (hD : Irreducible (quad u v)) (hs : Squarefree (actualLeft u v j)) :
    Squarefree (actualLeft u v j*(quad u v*(X+C j))) := by
  let Y := quad u v*(X+C j)
  have hno : ¬ (X : F5[X])∣Y := by
    rw [X_dvd_iff]
    change ¬ (quad u v*(X+C j)).coeff 0=0
    rw [mul_coeff_zero]
    have hc₁ : (quad u v).coeff 0=v := by simp [quad]
    have hc₂ : ((X:F5[X])+C j).coeff 0=j := by simp
    rw [hc₁,hc₂]
    exact mul_ne_zero hv hj
  have hcop : IsRelPrime (X:F5[X]) Y :=
    isRelPrime_iff_isCoprime.2 (irreducible_X.coprime_iff_not_dvd.2 hno)
  have hs' : IsRelPrime (actualLeft u v j) Y := by
    intro A ha ha'
    apply hcop ?_ ha'
    have hrel := dvd_sub ha' ha
    change A∣Y-actualLeft u v j at hrel
    have he : Y-actualLeft u v j=X := by
      have h := actualLeft_add_shift u v j
      change actualLeft u v j+X=Y at h
      linear_combination -h
    rwa [he] at hrel
  exact squarefree_mul_iff.2 ⟨hs',hs,right_prod_squarefree u v j hD⟩

/-- The two exact monic right complements from the selected
finite experiment, with the cutoff y=0. -/
noncomputable def Dfirst : Rough F5 2 0 :=
  ⟨quad 1 1,rough_zero_from_monic 2 _ (quad_monic_degree 1 1)
    tested_right_complements_irreducible.1.squarefree⟩

noncomputable def Dsecond : Rough F5 2 0 :=
  ⟨quad 2 4,rough_zero_from_monic 2 _ (quad_monic_degree 2 4)
    tested_right_complements_irreducible.2.squarefree⟩

abbrev WitnessRow := PencilRow F5 3 1 0

/-- The actual rough/squarefree affine source, slope 1, h=T,
fixed original degree-one right mark and fixed right complement. -/
noncomputable def genuineWitnessRows (D : Rough F5 2 0) : Finset WitnessRow :=
  (actualRoughRows F5 3 1 0 1).filter
    (fun z=>rowShift F5 3 1 0 1 z=X ∧ z.2.1=D)

/-- Original left mark signs, before their common degree weight. -/
noncomputable def witnessLeftMarkSign (P : F5[X]) : ℤ :=
  ∑ r : F5, if line r∣P then moebius F5 (P /ₘ line r) else 0

/-- Both original marks carry f(t)=t at mass 1/3. The equation is
unnormalized by the common empirical factor, which cannot make
the two distinct signed masses equal. -/
noncomputable def genuineWitnessMass (D : Rough F5 2 0) : ℚ :=
  (moebius F5 D.val : ℚ) *
    (∑ z ∈ genuineWitnessRows D,(witnessLeftMarkSign z.1.val : ℚ))/9

private theorem witness_row_fields
    (u v : F5) (D : Rough F5 2 0) (hD : D.val=quad u v)
    (z : WitnessRow) (hz : z∈genuineWitnessRows D) :
    let j := z.2.2.val.coeff 0
    j≠0 ∧ z.2.1=D ∧ z.2.2.val=X+C j ∧ z.1.val=actualLeft u v j := by
  let j := z.2.2.val.coeff 0
  obtain ⟨hs,hh,hzD⟩ := Finset.mem_filter.1 hz
  have hJ : z.2.2.val=X+C j := z.2.2.2.1.1.eq_X_add_C z.2.2.2.1.2
  have he : z.2.2.val*z.2.1.val-z.1.val=X := by
    simpa only [rowShift,pencilShift,Units.val_one,Polynomial.C_1,one_mul] using hh
  have hY : z.2.2.val*z.2.1.val=actualLeft u v j+X := by
    rw [hJ,hzD,hD,actualLeft_add_shift,mul_comm]
  have hX : z.1.val=actualLeft u v j := by
    rw [hY] at he
    linear_combination -he
  refine ⟨?_,hzD,hJ,hX⟩
  intro hj
  change j=0 at hj
  have hdivY : (X:F5[X]) ∣ z.2.2.val*z.2.1.val := by
    rw [hJ,hj,map_zero,add_zero]
    exact dvd_mul_right _ _
  have hdivX : (X:F5[X]) ∣ z.1.val := by
    have e : z.1.val=z.2.2.val*z.2.1.val-X := by linear_combination -he
    rw [e]
    exact dvd_sub hdivY (dvd_refl _)
  have hsq := (actual_row_source_sample F5 3 1 0 1 (by decide) z hs).2
  rw [(actual_row_affine F5 3 1 0 1 (by decide) z hs).2] at hsq
  exact irreducible_X.not_isUnit ((squarefree_mul_iff.1 hsq).1 hdivX hdivY)

private theorem witness_row_exists
    (u v : F5) (D : Rough F5 2 0) (hD : D.val=quad u v)
    (hDi : Irreducible (quad u v)) (hv : v≠0)
    (j : F5) (hj : j≠0) (hX : Squarefree (actualLeft u v j)) :
    ∃ z∈genuineWitnessRows D, z.2.2.val.coeff 0=j := by
  let x : Rough F5 3 0 :=
    ⟨actualLeft u v j,rough_zero_from_monic 3 _ (cubic_monic_degree _ _ _) hX⟩
  let J : M F5 1 := ⟨X+C j,monic_X_add_C j,natDegree_X_add_C j⟩
  let Dm : M F5 2 := ⟨D.val,D.2.1⟩
  have hAff : affine F5 1 X x.val=J.val*Dm.val := by
    change C (↑(1:F5ˣ):F5)*actualLeft u v j+X=(X+C j)*D.val
    rw [Units.val_one,Polynomial.C_1,one_mul,actualLeft_add_shift,hD,mul_comm]
  have hsq : Squarefree (x.val*affine F5 1 X x.val) := by
    rw [hAff]
    change Squarefree (actualLeft u v j*((X+C j)*D.val))
    rw [hD,mul_comm (X+C j)]
    exact witness_cross_squarefree u v j hv hj hDi hX
  have hm : affine F5 1 X x.val∈M F5 3 := by
    rw [hAff]
    refine ⟨J.2.1.mul Dm.2.1,?_⟩
    rw [J.2.1.natDegree_mul Dm.2.1,J.2.2,Dm.2.2]
  obtain ⟨z,hz,_,hzD,hzJ,hr⟩ := source_sample_realizes_pencil_row F5 3 1 0 1 X X_ne_zero
    x Dm J (rough_zero_from_monic 3 _ hm hsq.of_mul_right) hAff hsq
  refine ⟨z,Finset.mem_filter.2 ⟨hz,hr,Subtype.ext hzD⟩,?_⟩
  rw [hzJ]
  change ((X:F5[X])+C j).coeff 0=j
  simp

private theorem witness_row_counted_by_parameter
    (u v : F5) (D : Rough F5 2 0) (hD : D.val=quad u v)
    (hDi : Irreducible (quad u v)) (hv : v≠0)
    (hX : ∀ j : F5,j≠0 → Squarefree (actualLeft u v j)) :
    (∑ z ∈ genuineWitnessRows D,witnessLeftMarkSign z.1.val) =
      ∑ j : F5, if j=0 then 0 else leftSignTable (u+j) (v+u*j-1) (v*j) := by
  let S := genuineWitnessRows D
  let T := (Finset.univ : Finset F5).filter (fun j=>j≠0)
  let f (z : WitnessRow) := z.2.2.val.coeff 0
  have hf (z : WitnessRow) (hz : z∈S) : f z∈T :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _,(witness_row_fields u v D hD z hz).1⟩
  have huniq (z z' : WitnessRow) (hz : z∈S) (hz' : z'∈S) (he : f z=f z') : z=z' := by
    have ha := witness_row_fields u v D hD z hz
    have hb := witness_row_fields u v D hD z' hz'
    change f z≠0 ∧ z.2.1=D ∧ z.2.2.val=X+C (f z) ∧ z.1.val=actualLeft u v (f z) at ha
    change f z'≠0 ∧ z'.2.1=D ∧ z'.2.2.val=X+C (f z') ∧ z'.1.val=actualLeft u v (f z') at hb
    rw [he] at ha
    exact Prod.ext (Subtype.ext (ha.2.2.2.trans hb.2.2.2.symm))
      (Prod.ext (ha.2.1.trans hb.2.1.symm) (Subtype.ext (ha.2.2.1.trans hb.2.2.1.symm)))
  have hm (j : F5) (hj : j∈T) :
      ∑ z ∈ S.filter (fun z=>f z=j), witnessLeftMarkSign z.1.val =
        leftSignTable (u+j) (v+u*j-1) (v*j) := by
    have hj' := (Finset.mem_filter.1 hj).2
    obtain ⟨z,hz,hjz⟩ := witness_row_exists u v D hD hDi hv j hj' (hX j hj')
    have hjz' : f z=j := hjz
    have hsingle : S.filter (fun w=>f w=j)={z} := by
      ext w
      simp only [Finset.mem_filter,Finset.mem_singleton]
      constructor
      · rintro ⟨hw,hjw⟩
        exact huniq w z hw hz (hjw.trans hjz'.symm)
      · rintro rfl
        exact ⟨hz,hjz'⟩
    rw [hsingle,Finset.sum_singleton]
    have hlef := (witness_row_fields u v D hD z hz).2.2.2
    change z.1.val=actualLeft u v (f z) at hlef
    rw [hlef,hjz']
    exact left_sign_table_correct (u+j) (v+u*j-1) (v*j) (hX j hj')
  change (∑ z ∈ S,witnessLeftMarkSign z.1.val)=_
  rw [←Finset.sum_fiberwise_of_maps_to hf,Finset.sum_filter]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases h : j=0
  · simp [h]
  · rw [ite_eq_right h,ite_eq_left h]
    exact hm j (Finset.mem_filter.2 ⟨Finset.mem_univ _,h⟩)

/-- This shift is nonzero and admissible in the genuine affine family,
and the two original right complements are distinct coprime primes
of exactly the same degree and are both coprime to the shift. -/
theorem tested_genuine_shift_and_complements :
    (X : F5[X])∈admissibleShift F5 3 1 ∧
    Irreducible Dfirst.val ∧ Irreducible Dsecond.val ∧
    IsCoprime Dfirst.val Dsecond.val ∧
    IsCoprime Dfirst.val X ∧ IsCoprime Dsecond.val X := by
  have ha := tested_right_complements_irreducible.1
  have hb := tested_right_complements_irreducible.2
  change (X : F5[X])∈admissibleShift F5 3 1 ∧
    Irreducible (quad 1 1) ∧ Irreducible (quad 2 4) ∧
    IsCoprime (quad 1 1) (quad 2 4) ∧
    IsCoprime (quad 1 1) X ∧ IsCoprime (quad 2 4) X
  refine ⟨⟨X_ne_zero,?_⟩,ha,hb,?_,?_,?_⟩
  · simp [Polynomial.mem_degreeLT]
  · apply ha.coprime_iff_not_dvd.2
    intro he
    have he' := eq_of_monic_of_dvd_of_natDegree_le (quad_monic_degree 1 1).1
      (quad_monic_degree 2 4).1 he (by rw [(quad_monic_degree 1 1).2,(quad_monic_degree 2 4).2])
    have hc := congrArg (fun z : F5[X]=>z.eval 0) he'
    exact (by decide : (4:F5)≠1) (by simpa [quad] using hc)
  · apply ha.coprime_iff_not_dvd.2
    intro he
    have h := natDegree_le_of_dvd he (X_ne_zero (R:=F5))
    rw [(quad_monic_degree 1 1).2,natDegree_X] at h
    omega
  · apply hb.coprime_iff_not_dvd.2
    intro he
    have h := natDegree_le_of_dvd he (X_ne_zero (R:=F5))
    rw [(quad_monic_degree 2 4).2,natDegree_X] at h
    omega

/-- Kernel-checked obstruction: the two same-degree, same-type,
coprime genuine original-mark blocks at the same fixed nonzero shift
have opposite exact signed masses. This concerns a finite model
identity, not a limiting uniform estimate. -/
theorem genuine_degree_only_transfer_false :
    genuineWitnessMass Dfirst=1/3 ∧ genuineWitnessMass Dsecond=-(2/9) := by
  have ha := witness_row_counted_by_parameter 1 1 Dfirst rfl
    tested_right_complements_irreducible.1 (by decide) tested_left_samples_squarefree.1
  have hb := witness_row_counted_by_parameter 2 4 Dsecond rfl
    tested_right_complements_irreducible.2 (by decide) tested_left_samples_squarefree.2
  have ha' : ∑ z ∈ genuineWitnessRows Dfirst,(witnessLeftMarkSign z.1.val : ℚ) = -3 := by
    exact_mod_cast ha.trans tested_exact_left_sign_sums.1
  have hb' : ∑ z ∈ genuineWitnessRows Dsecond,(witnessLeftMarkSign z.1.val : ℚ) = 2 := by
    exact_mod_cast hb.trans tested_exact_left_sign_sums.2
  have hD₁ : moebius F5 Dfirst.val = -1 := tested_right_complements_irreducible.1.moebius_eq
  have hD₂ : moebius F5 Dsecond.val = -1 := tested_right_complements_irreducible.2.moebius_eq
  constructor
  · norm_num [genuineWitnessMass,ha',hD₁]
  · norm_num [genuineWitnessMass,hb',hD₂]

/-- The left mark formula really uses all monic proper degree-one
divisors once each. The coordinates r are just the unique roots of
these monic linear factors. -/
theorem witness_left_mark_all_original (P : F5[X]) :
    witnessLeftMarkSign P =
      ∑ E : M F5 1, if E.val∣P then moebius F5 (P /ₘ E.val) else 0 := by
  let e : F5 ≃ M F5 1 :=
    { toFun := fun r=>⟨line r,monic_X_sub_C r,natDegree_X_sub_C r⟩
      invFun := fun E=>-(E.val.coeff 0)
      left_inv := by
        intro r
        change -((line r).coeff 0)=r
        simp [line]
      right_inv := by
        intro E
        apply Subtype.ext
        change line (-(E.val.coeff 0))=E.val
        unfold line
        rw [map_neg,sub_neg_eq_add,←E.2.1.eq_X_add_C E.2.2] }
  exact e.sum_comp (fun E : M F5 1=>if E.val∣P then moebius F5 (P /ₘ E.val) else 0)

/-- Even restricted to irreducible and h-coprime right complements,
an exact degree-only value for the actual original marked mass is
contradicted. This is a finite identity obstruction, not an assertion
against a quantitative asymptotic for interior degree bands. -/
theorem no_exact_degree_only_conditional_mass :
    ¬ ∃ f : ℕ→ℚ,
      ∀ D : Rough F5 2 0, Irreducible D.val → IsCoprime D.val X →
        genuineWitnessMass D = f D.val.natDegree := by
  rintro ⟨f,hf⟩
  obtain ⟨_,hD₁,hD₂,_,hc₁,hc₂⟩ := tested_genuine_shift_and_complements
  obtain ⟨he₁,he₂⟩ := genuine_degree_only_transfer_false
  have ha := hf Dfirst hD₁ hc₁
  have hb := hf Dsecond hD₂ hc₂
  rw [he₁,Dfirst.2.1.2] at ha
  rw [he₂,Dsecond.2.1.2] at hb
  have hc : (1/3 : ℚ)=-(2/9) := ha.trans hb.symm
  norm_num at hc


/-- Any common degree-only surrogate incurs a definite error on at
least one genuine finite block, by the exact signed separation. -/
theorem common_degree_surrogate_error (c : ℚ) :
    (5/18 : ℚ) ≤ max |genuineWitnessMass Dfirst-c| |genuineWitnessMass Dsecond-c| := by
  obtain ⟨h₁,h₂⟩ := genuine_degree_only_transfer_false
  rw [h₁,h₂]
  have he : (1/3 : ℚ)-(-(2/9))=(1/3-c)+(c-(-(2/9))) := by ring
  have ht := abs_add_le (1/3-c) (c-(-(2/9)))
  rw [←he,abs_sub_comm c (-(2/9))] at ht
  norm_num at ht
  have h₁ := le_max_left |(1/3 : ℚ)-c| |-(2/9)-c|
  have h₂ := le_max_right |(1/3 : ℚ)-c| |-(2/9)-c|
  linarith only [ht,h₁,h₂]

/-- The mixed fixed-right block mass is negative, even though a
single common real degree-only mass would square nonnegatively.
The two right complements satisfy the genuine coprime filter. -/
theorem genuine_coprime_mixed_signed_product :
    IsCoprime Dfirst.val Dsecond.val ∧
      genuineWitnessMass Dfirst*genuineWitnessMass Dsecond=-(2/27) := by
  obtain ⟨h₁,h₂⟩ := genuine_degree_only_transfer_false
  refine ⟨tested_genuine_shift_and_complements.2.2.2.1,?_⟩
  norm_num [h₁,h₂]


end GenuineRows


end OddTwin.Certs.Quadrature.OrderedUnion.Empirical.CrossDFiveWitness
