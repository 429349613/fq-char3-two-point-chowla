module

public import OddTwin.Certs.EmpiricalInteriorAnchoredMass
public import OddTwin.Certs.QuadratureUniversalLogAffine
public import OddTwin.Certs.EmpiricalSelectedBand
import all OddTwin.Core.Basic
import Mathlib.Tactic

/-! A closed interior rectangle of genuine five-prime rows. The left
factorization is odd and survives the exact parity substitution;
the unsigned numerical model is not substituted for these rows. -/

@[expose] public section

namespace OddTwin.Certs.Quadrature.OrderedUnion.Empirical.InteriorParityRegion

open Polynomial Finset OddTwin MinimalPrimeStrip
open OddTwin.DiagonalPrimeSieveMass OddTwin.DoubleEmptyUnsharedPrime
open OddTwin.Mark OddTwin.AsymmetricRough
open UniversalBridge InteriorPencilFamily InteriorAnchoredSieve InteriorAnchoredMass
open scoped BigOperators Classical

noncomputable section

abbrev ndeg (k : ℕ) := 1000*k

def markCells (k : ℕ) : Finset (ℕ × ℕ) :=
  Icc (378*k) (380*k) ×ˢ Icc (397*k) (400*k)

abbrev u (k d : ℕ) : ℝ := (d : ℝ)/(ndeg k:ℝ)
abbrev v (k e : ℕ) : ℝ := (e : ℝ)/(ndeg k:ℝ)

theorem cell_bounds (k d e : ℕ) (hk : 0<k) (hc : (d,e)∈markCells k) :
    (378/1000:ℝ)≤u k d ∧ u k d≤380/1000 ∧
      (397/1000:ℝ)≤v k e ∧ v k e≤400/1000 := by
  obtain ⟨hd,he⟩ := mem_product.1 hc
  obtain ⟨hd₁,hd₂⟩ := mem_Icc.1 hd
  obtain ⟨he₁,he₂⟩ := mem_Icc.1 he
  have hp : (0:ℝ)<ndeg k := by dsimp [ndeg]; positivity
  have hd₁' : (378:ℝ)*k≤d := by exact_mod_cast hd₁
  have hd₂' : (d:ℝ)≤380*k := by exact_mod_cast hd₂
  have he₁' : (397:ℝ)*k≤e := by exact_mod_cast he₁
  have he₂' : (e:ℝ)≤400*k := by exact_mod_cast he₂
  refine ⟨(le_div_iff₀ hp).2 ?_,(div_le_iff₀ hp).2 ?_,
    (le_div_iff₀ hp).2 ?_,(div_le_iff₀ hp).2 ?_⟩ <;>
    push_cast <;> linarith

/-- The whole closed rectangle is retained with strict margins and
both orientations' PWL profile is already on its zero branch. -/
theorem closed_rectangle_geometry {u v : ℝ}
    (hu : (378/1000:ℝ)≤u) (hu' : u≤380/1000)
    (hv : (397/1000:ℝ)≤v) (hv' : v≤400/1000) :
    Retained u v ∧ 3/8<u ∧ 3/8<v ∧ u<v ∧ v<4*u-1 ∧ 5*v+2*u<3 ∧
      14*u+8*v<9 ∧ u+6*v<3 ∧ v<1/2 ∧
      1-2*u<27/100 ∧ 1-3*u+v<27/100 ∧ (1-2*u)/5<1/20 := by
  refine ⟨⟨by linarith,by linarith,by linarith,by linarith,?_⟩,
    by linarith,by linarith,by linarith,by linarith,by linarith,
    by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩
  rintro ⟨ha,_⟩
  linarith

/-- The literal source logarithmic kernel is sign-definite on this
rectangle. In particular, the odd-left/even-right signed subblock
does not disappear due to a kernel zero. -/
theorem closed_rectangle_log_kernel {u v : ℝ}
    (hu : (378/1000:ℝ)≤u) (hu' : u≤380/1000)
    (hv : (397/1000:ℝ)≤v) (hv' : v≤400/1000) :
    -(7/10000:ℝ)≤UniversalLogGrid.globalKernel u v ∧
      UniversalLogGrid.globalKernel u v≤ -(6/10000:ℝ) := by
  let c : ℝ := 384491/1000000
  have hη : UniversalLogGrid.globalKernel u v=(u-c)*(v-c)+1472549/10000000-c^2 := by
    unfold UniversalLogGrid.globalKernel
    rw [UniversalLogGrid.globalMark_zero_of_switch_le (by linarith : (3/8:ℝ)≤u),
      UniversalLogGrid.globalMark_zero_of_switch_le (by linarith : (3/8:ℝ)≤v),
      UniversalLogGrid.model_coefficients.1, UniversalLogGrid.model_coefficients.2]
    dsimp [c]
    ring
  have ha : 0≤v-c := by dsimp [c]; linarith
  have ha' : u-c≤0 := by dsimp [c]; linarith
  have hmin : ((378/1000:ℝ)-c)*((400/1000:ℝ)-c)≤(u-c)*(v-c) := by
    have hm : (378/1000:ℝ)-c≤0 := by dsimp [c]; norm_num
    exact (mul_le_mul_of_nonpos_left (sub_le_sub_right hv' c) hm).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_right hu c) ha)
  have hmax : (u-c)*(v-c)≤((380/1000:ℝ)-c)*((397/1000:ℝ)-c) := by
    have hm : 0≤(397/1000:ℝ)-c := by dsimp [c]; norm_num
    exact (mul_le_mul_of_nonpos_left (sub_le_sub_right hv c) ha').trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_right hu' c) hm)
  rw [hη]
  dsimp [c] at hmin hmax ⊢
  constructor <;> linarith

variable (F : Type*) [Field F] [Fintype F]

/-- Actual finite prime slot with a degree interval, not a weight
on unweighted monic polynomials. -/
def intervalPrimes (a b : ℕ) : Finset F[X] :=
  (smallPrimes b).filter fun P=>a≤P.natDegree

theorem mem_intervalPrimes {a b : ℕ} {P : F[X]} :
    P∈intervalPrimes F a b ↔ P.Monic ∧ Irreducible P ∧ a≤P.natDegree ∧ P.natDegree≤b := by
  rw [intervalPrimes,mem_filter,mem_smallPrimes]
  tauto

abbrev LowSlot (k : ℕ) := ↥(intervalPrimes F (290*k) (295*k))
abbrev MidSlot (k : ℕ) := ↥(intervalPrimes F (305*k) (313*k))

/-- Slots (E,A,B) and (J,D), with E and J the literal source marks. -/
abbrev ParityInputs (k d e : ℕ) :=
  (PrimeSlot F e × LowSlot F k × MidSlot F k) × (PrimeSlot F d × PrimeSlot F (ndeg k-d))

def leftPoly (k d e : ℕ) (z : ParityInputs F k d e) :=
  z.1.1.val*(z.1.2.1.val*z.1.2.2.val)

def rightPoly (k d e : ℕ) (z : ParityInputs F k d e) :=
  z.2.1.val*z.2.2.val

def degreeInputs (k d e : ℕ) : Finset (ParityInputs F k d e) :=
  univ.filter fun z=>e+z.1.2.1.val.natDegree+z.1.2.2.val.natDegree=ndeg k

def parityInputsAt (k d e : ℕ) (slope : Fˣ) (h : F[X]) : Finset (ParityInputs F k d e) :=
  (degreeInputs F k d e).filter fun z=>affine F slope h (leftPoly F k d e z)=rightPoly F k d e z

private theorem primeSlot_spec {a : ℕ} (P : PrimeSlot F a) :
    P.val.Monic ∧ P.val.natDegree=a ∧ Irreducible P.val :=
  mem_primesAtDegree_iff.1 P.2

omit [Fintype F] in
private theorem disjoint_degrees {P Q : F[X]} (hPm : P.Monic) (hPi : Irreducible P)
    (hQm : Q.Monic) (hQi : Irreducible Q) (hdeg : P.natDegree≠Q.natDegree) :
    IsCoprime P Q := by
  apply hPi.coprime_iff_not_dvd.2
  intro hd
  exact hdeg (congrArg natDegree (eq_of_monic_of_associated hPm hQm
    ((hPi.dvd_irreducible_iff_associated hQi).1 hd)))

private theorem left_cofactors_coprime (k d e : ℕ) (hk : 0<k)
    (z : ParityInputs F k d e) : IsCoprime z.1.2.1.val z.1.2.2.val := by
  have hA := (mem_intervalPrimes F).1 z.1.2.1.2
  have hB := (mem_intervalPrimes F).1 z.1.2.2.2
  exact disjoint_degrees F hA.1 hA.2.1 hB.1 hB.2.1 (by omega)

private theorem left_mark_coprime (k d e : ℕ) (hk : 0<k)
    (hc : (d,e)∈markCells k) (z : ParityInputs F k d e) :
    IsCoprime z.1.1.val (z.1.2.1.val*z.1.2.2.val) := by
  have he := (mem_Icc.1 (mem_product.1 hc).2).1
  have hE := primeSlot_spec F z.1.1
  have hA := (mem_intervalPrimes F).1 z.1.2.1.2
  have hB := (mem_intervalPrimes F).1 z.1.2.2.2
  exact (disjoint_degrees F hE.1 hE.2.2 hA.1 hA.2.1 (by omega)).mul_right
    (disjoint_degrees F hE.1 hE.2.2 hB.1 hB.2.1 (by omega))

theorem input_monic_pair (k d e : ℕ) (_hk : 0<k)
    (hc : (d,e)∈markCells k) (z : ParityInputs F k d e) (hz : z∈degreeInputs F k d e) :
    leftPoly F k d e z∈M F (ndeg k) ∧ rightPoly F k d e z∈M F (ndeg k) := by
  have hE := primeSlot_spec F z.1.1
  have hA := (mem_intervalPrimes F).1 z.1.2.1.2
  have hB := (mem_intervalPrimes F).1 z.1.2.2.2
  have hJ := primeSlot_spec F z.2.1
  have hD := primeSlot_spec F z.2.2
  have hh : e+z.1.2.1.val.natDegree+z.1.2.2.val.natDegree=ndeg k := (mem_filter.1 hz).2
  have hd := (mem_Icc.1 (mem_product.1 hc).1).2
  refine ⟨⟨hE.1.mul (hA.1.mul hB.1),?_⟩,⟨hJ.1.mul hD.1,?_⟩⟩
  · rw [leftPoly,hE.1.natDegree_mul (hA.1.mul hB.1),hA.1.natDegree_mul hB.1,hE.2.1]
    omega
  · rw [rightPoly,hJ.1.natDegree_mul hD.1,hJ.2.1,hD.2.1]
    dsimp [ndeg] at *
    omega

/-- The original local signed empirical kernel contribution on
these marked choices before any parity replacement. -/
def rawKernelWeight (k d e : ℕ) (z : ParityInputs F k d e) : ℝ :=
  UniversalLogGrid.globalKernel (u k d) (v k e) *
    (moebius F (leftPoly F k d e z /ₘ z.1.1.val):ℝ) *
    (moebius F (rightPoly F k d e z /ₘ z.2.1.val):ℝ)

/-- After the stated parity replacement on X, using the same mark
labels and right complement. The square factor is verified separately. -/
def parityKernelWeight (k d e : ℕ) (z : ParityInputs F k d e) : ℝ :=
  UniversalLogGrid.globalKernel (u k d) (v k e) *
    (1-(moebius F (leftPoly F k d e z):ℝ)) *
    (moebius F (rightPoly F k d e z /ₘ z.2.1.val):ℝ)

/-- The real source signs are +1 on A B and −1 on D, so the
odd-left replacement doubles, rather than deletes, this term. -/
theorem exact_parity_kernel_weight (k d e : ℕ) (hk : 0<k)
    (hc : (d,e)∈markCells k) (z : ParityInputs F k d e) :
    rawKernelWeight F k d e z = -UniversalLogGrid.globalKernel (u k d) (v k e) ∧
      parityKernelWeight F k d e z = -2*UniversalLogGrid.globalKernel (u k d) (v k e) := by
  have hE := primeSlot_spec F z.1.1
  have hJ := primeSlot_spec F z.2.1
  have hD := primeSlot_spec F z.2.2
  have hA := (mem_intervalPrimes F).1 z.1.2.1.2
  have hB := (mem_intervalPrimes F).1 z.1.2.2.2
  have hAB : moebius F (z.1.2.1.val*z.1.2.2.val)=1 := by
    unfold moebius
    rw [(left_cofactors_coprime F k d e hk z).isRelPrime.moebius_mul,
      hA.2.1.moebius_eq,hB.2.1.moebius_eq]
    norm_num
  have hX : moebius F (leftPoly F k d e z)=-1 := by
    unfold moebius at hAB ⊢
    rw [leftPoly,(left_mark_coprime F k d e hk hc z).isRelPrime.moebius_mul,hE.2.2.moebius_eq,hAB]
    norm_num
  have hDr : moebius F (rightPoly F k d e z /ₘ z.2.1.val)=-1 := by
    rw [rightPoly,mul_divByMonic_cancel_left _ hJ.1]
    exact hD.2.2.moebius_eq
  constructor
  · rw [rawKernelWeight,leftPoly,mul_divByMonic_cancel_left _ hE.1,hAB,hDr]
    push_cast
    ring
  · rw [parityKernelWeight,hX,hDr]
    push_cast
    ring

theorem parity_weight_range (k d e : ℕ) (hk : 0<k)
    (hc : (d,e)∈markCells k) (z : ParityInputs F k d e) :
    (3/2500:ℝ)≤parityKernelWeight F k d e z ∧ parityKernelWeight F k d e z≤7/5000 := by
  obtain ⟨hu,hu',hv,hv'⟩ := cell_bounds k d e hk hc
  have hb := closed_rectangle_log_kernel hu hu' hv hv'
  rw [(exact_parity_kernel_weight F k d e hk hc z).2]
  constructor <;> linarith


omit [Fintype F] in
private theorem prime_rough {P : F[X]} {y : ℕ} (hm : P.Monic)
    (hi : Irreducible P) (hy : y<P.natDegree) :
    P∈Rough F P.natDegree y := by
  refine ⟨⟨hm,rfl⟩,hi.squarefree,?_⟩
  intro Q hQ hd
  have h := eq_of_monic_of_associated hQ.1 hm ((hQ.2.dvd_irreducible_iff_associated hi).1 hd)
  rwa [h]

omit [Fintype F] in
private theorem multiply_rough {A B : F[X]} {a b y : ℕ}
    (hA : A∈Rough F a y) (hB : B∈Rough F b y) (hc : IsCoprime A B) :
    A*B∈Rough F (a+b) y := by
  refine ⟨⟨hA.1.1.mul hB.1.1,?_⟩,
    squarefree_mul_iff.2 ⟨hc.isRelPrime,hA.2.1,hB.2.1⟩,?_⟩
  · rw [hA.1.1.natDegree_mul hB.1.1,hA.1.2,hB.1.2]
  · intro P hP hd
    exact (hP.2.prime.dvd_mul.1 hd).elim (hA.2.2 P hP) (hB.2.2 P hP)

/-- Prime slots are fully genuine: the squarefree total product and
the two actual rough conditions hold, not only a statement about type. -/
theorem parity_input_actual_pairs (k d e y : ℕ) (hk : 0<k)
    (hc : (d,e)∈markCells k) (hy : y<290*k)
    (z : ParityInputs F k d e) (hz : z∈degreeInputs F k d e) :
    leftPoly F k d e z∈Rough F (ndeg k) y ∧ rightPoly F k d e z∈Rough F (ndeg k) y ∧
       Squarefree (leftPoly F k d e z*rightPoly F k d e z) := by
  have hd := mem_Icc.1 (mem_product.1 hc).1
  have he := mem_Icc.1 (mem_product.1 hc).2
  have hE := primeSlot_spec F z.1.1
  have hA := (mem_intervalPrimes F).1 z.1.2.1.2
  have hB := (mem_intervalPrimes F).1 z.1.2.2.2
  have hJ := primeSlot_spec F z.2.1
  have hD := primeSlot_spec F z.2.2
  have hDb : 620*k≤z.2.2.val.natDegree := by dsimp [ndeg] at *; omega
  have hdg : e+z.1.2.1.val.natDegree+z.1.2.2.val.natDegree=ndeg k := (mem_filter.1 hz).2
  have hcJD : IsCoprime z.2.1.val z.2.2.val :=
    disjoint_degrees F hJ.1 hJ.2.2 hD.1 hD.2.2 (by omega)
  have h₁ := multiply_rough F (prime_rough F hE.1 hE.2.2 (by omega : y<z.1.1.val.natDegree))
    (multiply_rough F
      (prime_rough F hA.1 hA.2.1 (by omega : y<z.1.2.1.val.natDegree))
      (prime_rough F hB.1 hB.2.1 (by omega : y<z.1.2.2.val.natDegree))
      (left_cofactors_coprime F k d e hk z)) (left_mark_coprime F k d e hk hc z)
  have h₁' : leftPoly F k d e z∈Rough F (ndeg k) y := by
    change leftPoly F k d e z ∈ Rough F _ _ at h₁
    rwa [← Nat.add_assoc,hE.2.1,hdg] at h₁
  have h₂ := multiply_rough F (prime_rough F hJ.1 hJ.2.2 (by omega : y<z.2.1.val.natDegree))
    (prime_rough F hD.1 hD.2.2 (by omega : y<z.2.2.val.natDegree)) hcJD
  have h₂' : rightPoly F k d e z∈Rough F (ndeg k) y := by
    change rightPoly F k d e z ∈ Rough F _ _ at h₂
    rw [hJ.2.1,hD.2.1, Nat.add_sub_of_le (by dsimp [ndeg]; omega)] at h₂
    exact h₂
  have hE' := (disjoint_degrees F hE.1 hE.2.2 hJ.1 hJ.2.2 (by omega)).mul_right
    (disjoint_degrees F hE.1 hE.2.2 hD.1 hD.2.2 (by omega))
  have hA' := (disjoint_degrees F hA.1 hA.2.1 hJ.1 hJ.2.2 (by omega)).mul_right
    (disjoint_degrees F hA.1 hA.2.1 hD.1 hD.2.2 (by omega))
  have hB' := (disjoint_degrees F hB.1 hB.2.1 hJ.1 hJ.2.2 (by omega)).mul_right
    (disjoint_degrees F hB.1 hB.2.1 hD.1 hD.2.2 (by omega))
  exact ⟨h₁',h₂',squarefree_mul_iff.2 ⟨(hE'.mul_left (hA'.mul_left hB')).isRelPrime,h₁'.2.1,h₂'.2.1⟩⟩

/-- In the right complement there is just the one D factor. For every
actual layer height the empty subset is the sole surviving selector. -/
theorem singleton_layer_exact (D H Δ : ℝ) (hΔ : 0<Δ) (hlo : Δ≤H) (hhi : H≤D) :
    (∑ T : Finset (Fin 1), SelectedBand.layerCoeff (fun _=>D) H Δ T)=1 := by
  classical
  rw [sum_eq_single_of_mem (∅ : Finset (Fin 1)) (mem_univ _)]
  · unfold SelectedBand.layerCoeff
    simp only [mobiusSign,card_empty,pow_zero,one_mul,mass,sum_empty,sieveRamp,sub_zero]
    rw [max_eq_right (hΔ.le.trans hlo),min_eq_left]
    show 1≤H/Δ
    exact (le_div_iff₀ hΔ).2 (by simpa using hlo)
  · intro T _ hT
    have h1 : T.card=1 := by
      have hu := card_le_univ T
      simp only [Fintype.card_fin] at hu
      have hp : 0<T.card := card_pos.2 (nonempty_iff_ne_empty.2 hT)
      omega
    have hm : mass (fun _=>D) T=D := by simp [mass,h1]
    simp [SelectedBand.layerCoeff,hm,sieveRamp,max_eq_left (sub_nonpos.2 hhi)]

/-- All strata remain live: their left degree gates are automatic
and the nonnegative right square is exactly 1. The stated cut and
height ceilings strictly contain those in the selected rectangle. -/
theorem parity_layer_square_exact {ι : Type*} [Fintype ι] (k d e : ℕ)
    (hk : 0<k) (hc : (d,e)∈markCells k) (z : ParityInputs F k d e)
    (α H c : ι→ℝ) (Δ : ℝ) (hΔ : 0<Δ) (hα : ∑ i,α i=1)
    (hH : ∀ i, Δ≤H i ∧ H i≤1/20) (hcut : ∀ i, c i≤27/100) :
    (∑ i,α i*
      (if c i≤min ((e:ℝ)/(ndeg k:ℝ))
        (min ((z.1.2.1.val.natDegree:ℝ)/(ndeg k:ℝ)) ((z.1.2.2.val.natDegree:ℝ)/(ndeg k:ℝ)))
       then (1:ℝ) else 0)*
        (∑ T : Finset (Fin 1),SelectedBand.layerCoeff
          (fun _=>(z.2.2.val.natDegree:ℝ)/(ndeg k:ℝ)) (H i) Δ T))^2=1 := by
  have hp : (0:ℝ)<ndeg k := by dsimp [ndeg]; positivity
  have hD := (primeSlot_spec F z.2.2).2.1
  have hA := (mem_intervalPrimes F).1 z.1.2.1.2
  have hB := (mem_intervalPrimes F).1 z.1.2.2.2
  have hd := (mem_Icc.1 (mem_product.1 hc).1).2
  have hDr : (620:ℝ)*k≤z.2.2.val.natDegree := by
    exact_mod_cast (by dsimp [ndeg] at hD; omega : 620*k≤z.2.2.val.natDegree)
  have hEr := (cell_bounds k d e hk hc).2.2.1
  have hAr : (290:ℝ)*k≤z.1.2.1.val.natDegree := by exact_mod_cast hA.2.2.1
  have hBr : (305:ℝ)*k≤z.1.2.2.val.natDegree := by exact_mod_cast hB.2.2.1
  have hleftA : (27/100:ℝ)≤(z.1.2.1.val.natDegree:ℝ)/(ndeg k:ℝ) := by
    apply (le_div_iff₀ hp).2
    dsimp [ndeg]; push_cast; linarith
  have hleftB : (27/100:ℝ)≤(z.1.2.2.val.natDegree:ℝ)/(ndeg k:ℝ) := by
    apply (le_div_iff₀ hp).2
    dsimp [ndeg]; push_cast; linarith
  have hright : (1/20:ℝ)≤(z.2.2.val.natDegree:ℝ)/(ndeg k:ℝ) := by
    apply (le_div_iff₀ hp).2
    dsimp [ndeg]; push_cast; linarith
  have hsel : ∀ i, c i≤min ((e:ℝ)/(ndeg k:ℝ))
      (min ((z.1.2.1.val.natDegree:ℝ)/(ndeg k:ℝ)) ((z.1.2.2.val.natDegree:ℝ)/(ndeg k:ℝ))) := by
    intro i
    exact (hcut i).trans (le_min (by linarith) (le_min hleftA hleftB))
  simp only [ite_eq_left (hsel _),singleton_layer_exact _ _ _ hΔ (hH _).1 ((hH _).2.trans hright),
    mul_one,hα,one_pow]


abbrev PrimeAnchors (d e : ℕ) := PrimeSlot F e × PrimeSlot F d

def sourceAnchors (k d e : ℕ) (z : ParityInputs F k d e) : PrimeAnchors F d e :=
  (z.1.1,z.2.1)

omit [Fintype F] in
private theorem short_prime_not_div (P : MonicPrime F) {Q : F[X]} (hm : Q.Monic) (hi : Irreducible Q)
    (hP : P.val.natDegree<Q.natDegree) : ¬ P.val∣Q := by
  intro hd
  exact hP.ne (congrArg natDegree (eq_of_monic_of_associated P.2.1 hm
    ((P.2.2.dvd_irreducible_iff_associated hi).1 hd)))

set_option maxHeartbeats 800000 in
/-- This bound is after summing ALL allowed A,B degrees and actual
prime choices within the literal anchored progression (at fixed h). -/
theorem parity_fixed_anchors_upper (hq : 3≤Fintype.card F)
    (k d e : ℕ) (hk : 0<k) (hc : (d,e)∈markCells k)
    (slope : Fˣ) (h : F[X]) (H : PrimeAnchors F d e) :
    (((parityInputsAt F k d e slope h).filter
        (fun z=>sourceAnchors F k d e z=H)).card:ℝ) ≤
      (Fintype.card F:ℝ)^(ndeg k-(e+d))/anchoredPairMass F (100*k) h := by
  classical
  let E := H.1.val
  let J := H.2.val
  let T := (parityInputsAt F k d e slope h).filter (fun z=>sourceAnchors F k d e z=H)
  let W := AnchoredBox F (ndeg k) slope h E J
  let Q (x : W) := ∀ P : MonicPrime F, P.val.natDegree≤100*k → ¬ badEvent F P x
  have hdg := mem_Icc.1 (mem_product.1 hc).1
  have heg := mem_Icc.1 (mem_product.1 hc).2
  have hE : E.Monic ∧ E.natDegree=e ∧ Irreducible E := primeSlot_spec F H.1
  have hJ : J.Monic ∧ J.natDegree=d ∧ Irreducible J := primeSlot_spec F H.2
  have hcop : IsCoprime E J := disjoint_degrees F hE.1 hE.2.2 hJ.1 hJ.2.2 (by omega)
  have hlen : (E*J).natDegree=e+d := by rw [hE.1.natDegree_mul hJ.1,hE.2.1,hJ.2.1]
  have hlen' : (E*J).natDegree+2*(100*k)≤ndeg k := by rw [hlen]; dsimp [ndeg]; omega
  have hoff (P : MonicPrime F) (hP : P.val.natDegree≤100*k) : IsCoprime (E*J) P.val := by
    rw [isCoprime_comm,P.2.2.coprime_iff_not_dvd]
    intro hh
    rcases P.2.2.prime.dvd_mul.1 hh with h | h
    · exact short_prime_not_div F P hE.1 hE.2.2 (by omega) h
    · exact short_prime_not_div F P hJ.1 hJ.2.2 (by omega) h
  have hs (z : ↥T) : affine F slope h (leftPoly F k d e z.val)=rightPoly F k d e z.val :=
    (mem_filter.1 (mem_filter.1 z.2).1).2
  have hdeg (z : ↥T) : z.val∈degreeInputs F k d e :=
    (mem_filter.1 (mem_filter.1 z.2).1).1
  have hEl (z : ↥T) : z.val.1.1.val=E :=
    congrArg (fun a : PrimeAnchors F d e=>a.1.val) (mem_filter.1 z.2).2
  have hJr (z : ↥T) : z.val.2.1.val=J :=
    congrArg (fun a : PrimeAnchors F d e=>a.2.val) (mem_filter.1 z.2).2
  let f (z : ↥T) : {x : W // Q x} :=
    ⟨⟨⟨leftPoly F k d e z.val,(input_monic_pair F k d e hk hc z.val (hdeg z)).1⟩,
      by change E∣leftPoly F k d e z.val; rw [leftPoly,← hEl z]; exact dvd_mul_right _ _,
      by change J∣affine F slope h (leftPoly F k d e z.val)
         rw [hs z,rightPoly,← hJr z]
         exact dvd_mul_right _ _⟩, by
      intro P hP hp
      have hA := (mem_intervalPrimes F).1 z.val.1.2.1.2
      have hB := (mem_intervalPrimes F).1 z.val.1.2.2.2
      have hD := primeSlot_spec F z.val.2.2
      have hDb : 620*k≤z.val.2.2.val.natDegree := by dsimp [ndeg] at *; omega
      change P.val∣leftPoly F k d e z.val ∨ P.val∣affine F slope h (leftPoly F k d e z.val) at hp
      rw [hs z,leftPoly,rightPoly,hEl z,hJr z] at hp
      rcases hp with hl | hr
      · rcases P.2.2.prime.dvd_mul.1 hl with h|h
        · exact short_prime_not_div F P hE.1 hE.2.2 (by omega) h
        · rcases P.2.2.prime.dvd_mul.1 h with ha | hb
          · exact short_prime_not_div F P hA.1 hA.2.1 (by omega) ha
          · exact short_prime_not_div F P hB.1 hB.2.1 (by omega) hb
      · rcases P.2.2.prime.dvd_mul.1 hr with h|h
        · exact short_prime_not_div F P hJ.1 hJ.2.2 (by omega) h
        · exact short_prime_not_div F P hD.1 hD.2.2 (by omega) h⟩
  have hfinj : Function.Injective f := by
    intro z z' hh
    have hX : leftPoly F k d e z.val=leftPoly F k d e z'.val :=
      congrArg (fun x : {x : W // Q x}=>x.val.val.val) hh
    have hY : rightPoly F k d e z.val=rightPoly F k d e z'.val :=
      (hs z).symm.trans ((congrArg (affine F slope h) hX).trans (hs z'))
    unfold leftPoly at hX
    unfold rightPoly at hY
    rw [hEl z,hEl z'] at hX
    rw [hJr z,hJr z'] at hY
    have hXY := mul_left_cancel₀ hE.1.ne_zero hX
    have hA := (mem_intervalPrimes F).1 z.val.1.2.1.2
    have hA' := (mem_intervalPrimes F).1 z'.val.1.2.1.2
    have hB' := (mem_intervalPrimes F).1 z'.val.1.2.2.2
    have ha : z.val.1.2.1.val ∣ z'.val.1.2.1.val*z'.val.1.2.2.val := by
      rw [←hXY]
      exact dvd_mul_right _ _
    have ha' := (hA.2.1.prime.dvd_mul.1 ha).resolve_right fun hd=>
      hA.2.1.not_isUnit ((disjoint_degrees F hA.1 hA.2.1 hB'.1 hB'.2.1
        (by omega)).isUnit_of_dvd hd)
    have heqA := eq_of_monic_of_associated hA.1 hA'.1
      ((hA.2.1.dvd_irreducible_iff_associated hA'.2.1).1 ha')
    rw [heqA] at hXY
    exact Subtype.ext (Prod.ext
      (Prod.ext (Subtype.ext ((hEl z).trans (hEl z').symm))
        (Prod.ext (Subtype.ext heqA) (Subtype.ext (mul_left_cancel₀ hA'.1.ne_zero hXY))))
      (Prod.ext (Subtype.ext ((hJr z).trans (hJr z').symm))
        (Subtype.ext (mul_left_cancel₀ hJ.1.ne_zero hY))))
  have hcard := Nat.card_le_card_of_injective f hfinj
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at hcard
  have hu := anchored_two_sided_upper F hq (ndeg k) (100*k) slope h E J hE.1 hJ.1
    hcop hlen' hoff Q (fun x hx P hP=>hx P hP)
  rw [hlen] at hu
  exact (show (T.card:ℝ)≤(Nat.card {x : W // Q x}:ℝ) by exact_mod_cast hcard).trans hu

private theorem primeSlot_card_mul_le (a : ℕ) (ha : 0<a) :
    Fintype.card (PrimeSlot F a)*a ≤ (Fintype.card F)^a := by
  rw [Fintype.card_coe]
  exact prime_family_card_mul_degree_le a ha _ (fun p hp => by
    obtain ⟨hm,hd,hi⟩ := mem_primesAtDegree_iff.1 hp
    exact ⟨⟨hm,hd⟩,hi⟩)

set_option maxHeartbeats 500000 in
/-- Pointwise at the prescribed h for every unit slope and every
degree point in the closed rectangle. Both anchor classes and all
left cofactor degree choices are aggregated. -/
theorem parity_shift_fibre_upper (hq : 3≤Fintype.card F)
    (k d e : ℕ) (hk : 0<k) (hc : (d,e)∈markCells k) (slope : Fˣ) (h : F[X]) :
    ((parityInputsAt F k d e slope h).card:ℝ) ≤ (Fintype.card F:ℝ)^(ndeg k) /
      ((e:ℝ)*(d:ℝ)*anchoredPairMass F (100*k) h) := by
  classical
  let S := parityInputsAt F k d e slope h
  let q := (Fintype.card F:ℝ)
  let G := anchoredPairMass F (100*k) h
  have hG : 0<G := anchoredPairMass_pos F hq (100*k) h
  have hdg := mem_Icc.1 (mem_product.1 hc).1
  have heg := mem_Icc.1 (mem_product.1 hc).2
  have he : (0:ℝ)<e := by exact_mod_cast (by omega : 0<e)
  have hd : (0:ℝ)<d := by exact_mod_cast (by omega : 0<d)
  have hq0 : 0<q := by dsimp [q]; positivity
  have hp (a : ℕ) (ha : 0<a) : (Fintype.card (PrimeSlot F a):ℝ)≤q^a/(a:ℝ) := by
    apply (le_div_iff₀ (by exact_mod_cast ha)).2
    dsimp only [q]
    exact_mod_cast primeSlot_card_mul_le F a ha
  have hA : (Fintype.card (PrimeAnchors F d e):ℝ)≤(q^e/e)*(q^d/d) := by
    rw [Fintype.card_prod,Nat.cast_mul]
    exact mul_le_mul (hp _ (by exact_mod_cast he)) (hp _ (by exact_mod_cast hd)) (by positivity)
      (by positivity)
  have heq : S.card=∑ H : PrimeAnchors F d e,(S.filter (fun z=>sourceAnchors F k d e z=H)).card :=
    card_eq_sum_card_fiberwise (f:=sourceAnchors F k d e) (fun _ _=>mem_univ _)
  calc
    _ = ∑ H : PrimeAnchors F d e,((S.filter (fun z=>sourceAnchors F k d e z=H)).card:ℝ) := by
      change (S.card:ℝ)=_
      rw [heq,Nat.cast_sum]
    _ ≤ ∑ _H : PrimeAnchors F d e,q^(ndeg k-(e+d))/G :=
      sum_le_sum (fun H _=>parity_fixed_anchors_upper F hq k d e hk hc slope h H)
    _ = (Fintype.card (PrimeAnchors F d e):ℝ)*(q^(ndeg k-(e+d))/G) := by simp [nsmul_eq_mul]
    _ ≤ ((q^e/e)*(q^d/d))*(q^(ndeg k-(e+d))/G) := mul_le_mul_of_nonneg_right hA (by positivity)
    _ = _ := by
      have hs : e+d+(ndeg k-(e+d))=ndeg k := by dsimp [ndeg]; omega
      change _=q^(ndeg k)/((e:ℝ)*(d:ℝ)*G)
      have hpw : q^e*q^d*q^(ndeg k-(e+d))=q^(ndeg k) := by rw [←pow_add,←pow_add,hs]
      rw [← hpw]
      field_simp


/-- This is the actual selected block after parity replacement and
the nonnegative layer square (which is 1 on these rows), with
the manuscript empirical normalization. -/
def parityCellMass (k d e : ℕ) (slope : Fˣ) (h : F[X]) : ℝ :=
  (ndeg k:ℝ)^2*(∑ z∈parityInputsAt F k d e slope h,parityKernelWeight F k d e z) /
    ((Fintype.card F:ℝ)^(ndeg k)*singularSeries F h)

def cellScale (k : ℕ) : ℝ :=
  ((50*k+1:ℕ):ℝ)-((50*k-1:ℕ):ℝ)/(Fintype.card F:ℝ)

set_option maxHeartbeats 600000 in
/-- Explicit normalized pointwise upper per marked degree cell,
already summed over all left cofactor degree choices. -/
theorem parity_cell_mass_upper (hq : 3≤Fintype.card F)
    (k d e : ℕ) (hk : 0<k) (hc : (d,e)∈markCells k)
    (slope : Fˣ) (h : F[X]) (h0 : h≠0) :
    0≤parityCellMass F k d e slope h ∧
      parityCellMass F k d e slope h≤1/(100*(cellScale F k)^2*(singularSeries F 1)^2) := by
  classical
  let q := (Fintype.card F:ℝ)
  let G := anchoredPairMass F (100*k) h
  let S := singularSeries F (1:F[X])
  let H := singularSeries F h
  let B := cellScale F k
  let R := parityInputsAt F k d e slope h
  let C := ∑ z∈R,parityKernelWeight F k d e z
  have hq0 : 0<q := by dsimp [q]; positivity
  have hG : 0<G := anchoredPairMass_pos F hq (100*k) h
  have hS : 0<S := singularSeries_pos F hq one_ne_zero
  have hH : 0<H := singularSeries_pos F hq h0
  have hB : 0<B := explicitSquarefreeMass_pos (F:=F) (50*k)
  have hN : (0:ℝ)<ndeg k := by dsimp [ndeg]; positivity
  obtain ⟨hu,_,hv,_⟩ := cell_bounds k d e hk hc
  have hd : (3/8:ℝ)*(ndeg k:ℝ)≤d := (le_div_iff₀ hN).1 (by linarith)
  have he : (3/8:ℝ)*(ndeg k:ℝ)≤e := (le_div_iff₀ hN).1 (by linarith)
  have hd0 : (0:ℝ)<d := (by positivity : (0:ℝ)<(3/8:ℝ)*ndeg k).trans_le hd
  have he0 : (0:ℝ)<e := (by positivity : (0:ℝ)<(3/8:ℝ)*ndeg k).trans_le he
  have hED : ((3/8:ℝ)*(ndeg k:ℝ))^2≤(e:ℝ)*d := by
    rw [pow_two]
    exact mul_le_mul he hd (by positivity) (by positivity)
  have hcoeff : (7/5000:ℝ)*(ndeg k:ℝ)^2≤(1/100:ℝ)*(e:ℝ)*d := by
    calc
      _ ≤ (1/100:ℝ)*(((3/8:ℝ)*(ndeg k:ℝ))^2) := by nlinarith [sq_nonneg (ndeg k:ℝ)]
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hED (by norm_num)
  have hD : B^2*S^2≤G*H :=
    anchored_pair_mass_quadratic F hq (50*k) (100*k) (by omega) h h0
  have hCn : 0≤C := sum_nonneg fun z _=>
    (by norm_num : (0:ℝ)≤3/2500).trans (parity_weight_range F k d e hk hc z).1
  have hC : C≤(7/5000:ℝ)*(R.card:ℝ) := by
    calc
      _ ≤ ∑ _z∈R,(7/5000:ℝ) := sum_le_sum
        (fun z _=>(parity_weight_range F k d e hk hc z).2)
      _ = _ := by simp [nsmul_eq_mul,mul_comm]
  have hC' : C≤(7/5000:ℝ)*q^(ndeg k)/((e:ℝ)*(d:ℝ)*G) := by
    rw [mul_div_assoc]
    exact hC.trans (mul_le_mul_of_nonneg_left
      (parity_shift_fibre_upper F hq k d e hk hc slope h) (by norm_num))
  have hQ : (ndeg k:ℝ)^2*C≤(1/100:ℝ)*q^(ndeg k)/G := by
    calc
      _ ≤ (ndeg k:ℝ)^2*((7/5000:ℝ)*q^(ndeg k)/((e:ℝ)*(d:ℝ)*G)) :=
        mul_le_mul_of_nonneg_left hC' (sq_nonneg _)
      _ = ((7/5000:ℝ)*(ndeg k:ℝ)^2)*q^(ndeg k)/((e:ℝ)*(d:ℝ)*G) := by ring
      _ ≤ ((1/100:ℝ)*(e:ℝ)*d)*q^(ndeg k)/((e:ℝ)*(d:ℝ)*G) := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff (by positivity)) (by positivity)
      _ = _ := by field_simp [he0.ne',hd0.ne',hG.ne']
  change 0≤(ndeg k:ℝ)^2*C/(q^(ndeg k)*H) ∧
    (ndeg k:ℝ)^2*C/(q^(ndeg k)*H)≤1/(100*B^2*S^2)
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ ((1/100:ℝ)*q^(ndeg k)/G)/(q^(ndeg k)*H) :=
      div_le_div_of_nonneg_right hQ (by positivity)
    _ = 1/(100*(G*H)) := by field_simp [hq0.ne',hG.ne',hH.ne']
    _ ≤ _ := by
      rw [mul_assoc]
      exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hD (by norm_num))

/-- Exact accumulation across any finite set of retained degree cells.
A bound of order k⁻² per cell vanishes here only for o(k²) cells. -/
theorem parity_degree_sum_upper (hq : 3≤Fintype.card F)
    (k : ℕ) (hk : 0<k) (Γ : Finset (ℕ×ℕ)) (hΓ : Γ⊆markCells k)
    (slope : Fˣ) (h : F[X]) (h0 : h≠0) :
    0≤(∑ p∈Γ,parityCellMass F k p.1 p.2 slope h) ∧
      (∑ p∈Γ,parityCellMass F k p.1 p.2 slope h) ≤
        (Γ.card:ℝ)/(100*(cellScale F k)^2*(singularSeries F 1)^2) := by
  have hp (p : ℕ×ℕ) (hm : p∈Γ) :=
    parity_cell_mass_upper F hq k p.1 p.2 hk (hΓ hm) slope h h0
  refine ⟨sum_nonneg (fun p hm=>(hp p hm).1),?_⟩
  calc
    _ ≤ ∑ _p∈Γ,1/(100*(cellScale F k)^2*(singularSeries F 1)^2) :=
      sum_le_sum (fun p hm=>(hp p hm).2)
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_one_div]

theorem markCells_card (k : ℕ) : (markCells k).card=(2*k+1)*(3*k+1) := by
  rw [markCells,card_product,Nat.card_Icc,Nat.card_Icc]
  have hd : 380*k+1-378*k=2*k+1 := by omega
  have he : 400*k+1-397*k=3*k+1 := by omega
  rw [hd,he]

/-- In particular, the closed rectangle has quadratically many
classes: the isolated-cell decay cannot be summed as a vanishing bound. -/
theorem parity_closed_rectangle_upper (hq : 3≤Fintype.card F)
    (k : ℕ) (hk : 0<k) (slope : Fˣ) (h : F[X]) (h0 : h≠0) :
    (∑ p∈markCells k,parityCellMass F k p.1 p.2 slope h) ≤
      ((2*k+1:ℕ):ℝ)*((3*k+1:ℕ):ℝ)/
        (100*(cellScale F k)^2*(singularSeries F 1)^2) := by
  have h := (parity_degree_sum_upper F hq k hk (markCells k) (by rfl) slope h h0).2
  rwa [markCells_card,Nat.cast_mul] at h


end

end OddTwin.Certs.Quadrature.OrderedUnion.Empirical.InteriorParityRegion
