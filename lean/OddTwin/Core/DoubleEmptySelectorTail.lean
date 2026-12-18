module

public import OddTwin.Core.DoubleEmptyHankelBand
public import OddTwin.Core.DoubleEmptyScaledPrimeSieve
public import OddTwin.Core.DoubleEmptySmoothingTransport

import all OddTwin.Core.CartierWronskian
import Mathlib.Tactic

/-! The actual signed Wronskian selector is invariant under the
source period. Exact conditioning and the scaled prime sieve then
give its Fourier tail, conditional on the same-class prime lower. -/

@[expose] public section

open scoped BigOperators Polynomial Classical
open Polynomial Finset
open OddTwin.CartierWronskian OddTwin.DoubleEmptyHankelSpan OddTwin.DoubleEmptyHankelBand
open OddTwin.SignedFourierProjection OddTwin.DoubleEmptyScaledPrimeSieve

namespace OddTwin.DoubleEmptySelectorTail

noncomputable section

variable {F : Type*} [Field F]

/-- Finite conditioning on a subtype is exactly a ratio of original
weighted expectations; there is no extra ambient cardinality. -/
theorem expect_subtype_eq_indicator_ratio {U : Type*} [Fintype U] [Nonempty U]
    (P : U → Prop) (f : U → ℝ) :
    (𝔼 x : {x : U // P x}, f x.1) =
      (𝔼 x : U, if P x then f x else 0) / (𝔼 x : U, if P x then (1 : ℝ) else 0) := by
  have hs (g : U → ℝ) : (∑ x ∈ univ.filter P, g x) = ∑ x : {x : U // P x}, g x.1 :=
    sum_subtype (p := P) _ (by simp) g
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,
    ← sum_filter,← sum_filter,hs,hs,sum_const,nsmul_eq_mul,mul_one]
  have hU : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact (div_div_div_cancel_right₀ hU _ _).symm

/-- Literal pair chart: the ordinary auxiliary D degree is s and
the smoothing shift degree is c, with n=s+pc. The free digits
already spent in the pair subclass are deg I plus h. -/
structure Chart (F : Type*) [Field F] (p : ℕ) where
  n : ℕ
  s : ℕ
  c : ℕ
  h : ℕ
  I : F[X]
  hI : I ≠ 0
  hs0 : 0 < s
  Dₐ : M F s
  Pₐ : M F n
  target : F[X]
  balance : n=s+p*c
  shortD : I.natDegree+h≤s
  shortY : I.natDegree+h≤c

namespace Chart

variable {p : ℕ} (C : Chart F p)

def ell : ℕ := C.I.natDegree+C.h
def nx : ℕ := C.n-C.ell
def sd : ℕ := C.s-C.ell
def cy : ℕ := C.c-C.ell

abbrev XBox := V F C.nx
abbrev DBox := V F C.sd
abbrev YBox := V F C.cy

def D (d : C.DBox) : F[X] := C.Dₐ.1+C.I*d.1
def P (x : C.XBox) : F[X] := C.Pₐ.1+C.I*x.1
def Q (x : C.XBox) : F[X] := C.target-C.P x

abbrev PrimeD := {d : C.DBox // Irreducible (C.D d)}

theorem mult_D_degree_cap : C.I.natDegree+C.sd ≤ C.s := by
  have h := C.shortD
  dsimp only [sd,ell]
  omega

theorem D_monic_degree (d : C.DBox) : C.D d ∈ M F C.s :=
  scaled_mem_monic C.I C.mult_D_degree_cap C.Dₐ d

theorem matrix_atom_cap : (C.I^p).natDegree+C.sd+p*C.cy ≤ C.nx :=
  source_matrix_atom_cap C.I C.balance C.shortD C.shortY

/-- Realization of a D′ coordinate in the exact prescribed monic
residue/top class, before any primality restriction. -/
def conditionedD (d : C.DBox) : ConditionalSmoothingBox.Conditioned C.s C.Dₐ C.I (C.s-C.h) := by
  have hEq : C.D d-C.Dₐ.1=C.I*d.1 := by rw [D,add_sub_cancel_left]
  have hfree : C.s-C.h-C.I.natDegree=C.sd := by dsimp [sd,ell]; omega
  have hmem := (ConditionalSmoothingBox.mem_box_mul_iff C.hI
    (t := C.s-C.h) (x := d.1)).mpr (hfree.symm ▸ d.2)
  exact ⟨⟨C.D d,C.D_monic_degree d⟩,by rw [hEq]; exact ⟨dvd_mul_right _ _,hmem⟩⟩

/-- Monicity, congruence and the same top digits are preserved
throughout the actual P-coordinate box used for the Fourier sum. -/
def conditionedP (x : C.XBox) : ConditionalSmoothingBox.Conditioned C.n C.Pₐ C.I (C.n-C.h) := by
  have hdeg : C.I.natDegree+C.nx ≤ C.n := by
    have h := C.shortD
    have hn := C.balance
    dsimp [nx,ell]
    omega
  have hEq : C.P x-C.Pₐ.1=C.I*x.1 := by rw [P,add_sub_cancel_left]
  have hfree : C.n-C.h-C.I.natDegree=C.nx := by dsimp [nx,ell]; omega
  have hmem := (ConditionalSmoothingBox.mem_box_mul_iff C.hI
    (t := C.n-C.h) (x := x.1)).mpr (hfree.symm ▸ x.2)
  exact ⟨⟨C.P x,scaled_mem_monic C.I hdeg C.Pₐ x⟩,by rw [hEq]; exact ⟨dvd_mul_right _ _,hmem⟩⟩

/-- The exact signed period direction on X, before identifying its
polynomial value with a coefficient-box element. -/
def direction (d : C.DBox) (ε : F) (Y : F[X]) : F[X] :=
  ε • (C.D d * C.I^(p-1) * Y^p)

theorem direction_degree (hp : 0 < p) (d : C.DBox) (ε : F) (Y : C.YBox) :
    C.direction d ε Y.1 ∈ V F C.nx := by
  rw [Polynomial.mem_degreeLT]
  unfold direction
  apply (degree_smul_le _ _).trans_lt
  by_cases hy : Y.1=0
  · simp [hy,hp.ne']
  have hY := Polynomial.mem_degreeLT.mp Y.2
  rw [degree_eq_natDegree hy] at hY
  have hyc : Y.1.natDegree < C.cy := by exact_mod_cast hY
  have hpY := Nat.mul_lt_mul_of_pos_left hyc hp
  have hd : (C.D d*C.I^(p-1)*Y.1^p).natDegree ≤
      C.s+(p-1)*C.I.natDegree+p*Y.1.natDegree := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_pow]
    apply Nat.add_le_add_right
    exact natDegree_mul_le.trans (by rw [natDegree_pow, (C.D_monic_degree d).2])
  have hc : C.cy+C.ell=C.c := Nat.sub_add_cancel C.shortY
  have hp1 : p-1+1=p := by omega
  have hi : (p-1)*C.I.natDegree+C.I.natDegree=p*C.I.natDegree := by
    nth_rewrite 2 [← one_mul C.I.natDegree]
    rw [← Nat.add_mul,hp1]
  have hh : (p-1)*C.h+C.h=p*C.h := by
    nth_rewrite 2 [← one_mul C.h]
    rw [← Nat.add_mul,hp1]
  have he : C.s+(p-1)*C.I.natDegree+p*C.cy+C.ell+(p-1)*C.h=C.n := by
    calc
      _ = C.s + p*C.cy + ((p-1)*C.I.natDegree+C.I.natDegree) + ((p-1)*C.h+C.h) := by
        dsimp only [ell]; ring
      _ = C.s + p*(C.cy+C.ell) := by rw [hi,hh]; dsimp only [ell]; ring
      _ = _ := by rw [hc,← C.balance]
  exact degree_le_natDegree.trans_lt (by exact_mod_cast
    (show (C.D d*C.I^(p-1)*Y.1^p).natDegree < C.n-C.ell by omega))

variable [Fact p.Prime] [CharP F p]

/-- Frobenius makes the direction an additive homomorphism,
not an assumed abstract period. -/
def periodMap (d : C.DBox) (ε : F) : C.YBox →+ C.XBox where
  toFun Y := ⟨C.direction d ε Y.1,C.direction_degree (Fact.out : p.Prime).pos d ε Y⟩
  map_zero' := by ext; simp [direction,(Fact.out : p.Prime).ne_zero]
  map_add' Y Z := by
    apply Subtype.ext
    change C.direction d ε (Y.1+Z.1) = C.direction d ε Y.1+C.direction d ε Z.1
    simp only [direction,add_pow_char,mul_add,smul_add]

theorem periodMap_val (d : C.DBox) (ε : F) (Y : C.YBox) :
    (C.periodMap d ε Y).1 = C.direction d ε Y.1 := rfl

theorem periodMap_P_shift (d : C.DBox) (ε : F) (x : C.XBox) (Y : C.YBox) :
    C.P (x+C.periodMap d ε Y) = C.P x + ε • (C.D d*(C.I*Y.1)^p) := by
  have hI : C.I^p = C.I * C.I^(p-1) := by
    rw [← pow_succ',Nat.sub_add_cancel ((Fact.out : p.Prime).pos)]
  change C.Pₐ.1+C.I*(x.1+C.direction d ε Y.1)=_
  rw [direction,P,mul_add,add_assoc,mul_smul_comm,mul_pow]
  have he : C.I*(C.D d*C.I^(p-1)*Y.1^p)=C.D d*(C.I^p*Y.1^p) := by rw [hI]; ring
  rw [he]

end Chart

section Invariance

variable {p : ℕ} [Fact p.Prime] [CharP F p]

omit [Fact p.Prime] in
/-- Both signs of a constant multiple of a Frobenius shift preserve
the literal Wronskian. -/
theorem wronskian_const_frobenius_shift (D P Z : F[X]) (ε : F) :
    wronskian D (P+ε • (D*Z^p)) = wronskian D P := by
  have hz : (Z^p).derivative=0 := by
    rw [derivative_pow,CharP.cast_eq_zero F p,C_0,zero_mul,zero_mul]
  simp only [wronskian,Algebra.smul_def,Polynomial.algebraMap_eq,derivative_add,derivative_mul,
    derivative_C,hz,zero_mul,mul_zero,zero_add,add_zero]
  ring

theorem pair_wronskians_periodic (C : Chart F p) (d : C.DBox) (ε : F)
    (x : C.XBox) (Y : C.YBox) :
    wronskian (C.D d) (C.P (x+C.periodMap d ε Y)) = wronskian (C.D d) (C.P x) ∧
      wronskian (C.D d) (C.Q (x+C.periodMap d ε Y)) = wronskian (C.D d) (C.Q x) := by
  constructor
  · rw [C.periodMap_P_shift,wronskian_const_frobenius_shift (p := p)]
  · rw [Chart.Q,Chart.Q,C.periodMap_P_shift]
    have he : C.target-(C.P x+ε • (C.D d*(C.I*Y.1)^p)) =
        (C.target-C.P x)+(-ε) • (C.D d*(C.I*Y.1)^p) := by rw [neg_smul]; abel
    rw [he, wronskian_const_frobenius_shift (p := p)]

/-- A fixed-pair selector that is a function of D and the two actual
Wronskians is periodic. No asserted probability of smoothness,
simple divisibility, or cancellation is used. -/
theorem selector_periodic (C : Chart F p) (sel : F[X] → F[X] → F[X] → ℂ)
    (d : C.DBox) (ε : F) (x : C.XBox) (Y : C.YBox) :
    sel (C.D d) (wronskian (C.D d) (C.P (x+C.periodMap d ε Y)))
        (wronskian (C.D d) (C.Q (x+C.periodMap d ε Y))) =
      sel (C.D d) (wronskian (C.D d) (C.P x)) (wronskian (C.D d) (C.Q x)) := by
  obtain ⟨hP,hQ⟩ := pair_wronskians_periodic C d ε x Y
  rw [hP,hQ]

end Invariance

/-- A canonical linear extension of a functional on the box, agreeing
with it exactly on every boxed polynomial. This extension is only
used where the degree bound places matrix atoms and periods inside. -/
def extendBoxFunctional {N : ℕ} (w : V F N →ₗ[F] F) : F[X] →ₗ[F] F :=
  residueExtension w (monic_X_pow N) (by rw [natDegree_X_pow])

theorem extendBoxFunctional_agrees {N : ℕ} (w : V F N →ₗ[F] F) (x : V F N) :
    extendBoxFunctional w x.1=w x := by
  apply residueExtension_agrees
  intro a ha
  by_cases h0 : a.1=0
  · have hz : a=0 := Subtype.ext h0
    rw [hz,map_zero]
  · have hN := natDegree_le_of_dvd ha h0
    rw [natDegree_X_pow] at hN
    have haN := Polynomial.mem_degreeLT.mp a.2
    rw [degree_eq_natDegree h0] at haN
    exact False.elim ((not_le_of_gt (by exact_mod_cast haN)) hN)

theorem hankelMatrix_extendBox {N p s c : ℕ} (w : V F N →ₗ[F] F)
    (B : F[X]) (hcap : B.natDegree+s+p*c ≤ N) :
    hankelMatrix (extendBoxFunctional w) B p s c = boxHankelMatrix w B hcap := by
  ext u v
  exact extendBoxFunctional_agrees w (coefficientAtom B hcap u v)

section PrimeTail

variable {p : ℕ} [Fact p.Prime] [CharP F p] [PerfectRing F p] [Fintype F]

omit [PerfectRing F p] [Fintype F] in
theorem period_annihilation_iff_literal (C : Chart F p)
    (ψ₀ : AddChar F ℂ) (ψ : AddChar C.XBox ℂ) (w : C.XBox →ₗ[F] F)
    (hw : ∀ x, ψ x=ψ₀ (w x)) (d : C.DBox) (ε : F) :
    (∀ Y : C.YBox, ψ (C.periodMap d ε Y)=1) ↔
      annihilatesDirection (p := p) ψ₀ (extendBoxFunctional w) C.Dₐ.1 C.I ε C.cy d := by
  constructor
  · intro h Y hY
    let Z : C.YBox := ⟨Y,Polynomial.mem_degreeLT.mpr hY⟩
    have he := h Z
    rw [hw,← extendBoxFunctional_agrees w (C.periodMap d ε Z),C.periodMap_val] at he
    exact he
  · intro h Y
    rw [hw,← extendBoxFunctional_agrees w (C.periodMap d ε Y),C.periodMap_val]
    exact h Y.1 (Polynomial.mem_degreeLT.mp Y.2)

omit [PerfectRing F p] in
theorem prime_subtype_annihilation_eq_ratio (C : Chart F p) (ψ₀ : AddChar F ℂ)
    (ψ : AddChar C.XBox ℂ) (w : C.XBox →ₗ[F] F)
    (hw : ∀ x, ψ x=ψ₀ (w x)) (ε : F) :
    (𝔼 d : C.PrimeD, if ∀ Y : C.YBox, ψ (C.periodMap d.1 ε Y)=1 then (1 : ℝ) else 0) =
      (𝔼 d : C.DBox, if annihilatesDirection (p := p) ψ₀ (extendBoxFunctional w) C.Dₐ.1 C.I ε C.cy d
        then primeChartIndicator C.Dₐ.1 C.I d else 0) /
        (𝔼 d : C.DBox, primeChartIndicator C.Dₐ.1 C.I d) := by
  let m (d : C.DBox) : ℝ := if ∀ Y : C.YBox, ψ (C.periodMap d ε Y)=1 then 1 else 0
  change (𝔼 d : {d : C.DBox // Irreducible (C.D d)}, m d.1) = _
  rw [expect_subtype_eq_indicator_ratio (fun d : C.DBox => Irreducible (C.D d)) m]
  congr 1
  apply expect_congr rfl
  intro d _
  change (if Irreducible (C.D d) then
      if ∀ Y : C.YBox, ψ (C.periodMap d ε Y)=1 then (1 : ℝ) else 0 else 0) =
    (if annihilatesDirection (p := p) ψ₀ (extendBoxFunctional w) C.Dₐ.1 C.I ε C.cy d
      then if Irreducible (C.D d) then 1 else 0 else 0)
  simp only [period_annihilation_iff_literal C ψ₀ ψ w hw d ε]
  by_cases hD : Irreducible (C.D d) <;> simp only [hD,ite_true,ite_false,ite_self]

omit [Fact p.Prime] [CharP F p] [PerfectRing F p] [Fintype F] in
/-- The polynomial loss does not change monotonicity of the
exponential tail from rank one on for q≥3. -/
theorem rank_square_factor_antitone {q : ℝ} (hq : 3≤q) {T r : ℕ}
    (hT : 1≤T) (hr : T≤r) :
    (((r+1 : ℕ) : ℝ)^2 / q^r) ≤ (((T+1 : ℕ) : ℝ)^2 / q^T) := by
  have hq0 : 0<q := by linarith
  induction r,hr using Nat.le_induction with
  | base => rfl
  | succ r hTr ih =>
    refine le_trans ?_ ih
    let R := ((r+1 : ℕ) : ℝ)
    let S := ((r+1+1 : ℕ) : ℝ)
    have hR : 2≤R := by
      dsimp only [R]
      exact_mod_cast (show 2≤r+1 by omega)
    have hS : S=R+1 := by dsimp [R,S]; push_cast; ring
    have hshort : S≤(3/2 : ℝ)*R := by rw [hS]; linarith
    have hS0 : 0≤S := by positivity
    have hnum : S^2 ≤ q*R^2 := calc
      _ ≤ ((3/2 : ℝ)*R)^2 := pow_le_pow_left₀ hS0 hshort 2
      _ = (9/4 : ℝ)*R^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    change S^2/q^(r+1) ≤ R^2/q^r
    apply (div_le_div_iff₀ (pow_pos hq0 _) (pow_pos hq0 _)).mpr
    calc
      _ ≤ (q*R^2)*q^r := mul_le_mul_of_nonneg_right hnum (pow_nonneg hq0.le _)
      _ = _ := by rw [pow_succ]; ring

/-- Uniform average of a selector over the actual prime D-subclass.
The selector may apply any bounded test to D and its two Wronskians. -/
def averageSelector (C : Chart F p)
    (sel : F[X] → F[X] → F[X] → ℂ) (x : C.XBox) : ℂ :=
  𝔼 d : C.PrimeD, sel (C.D d.1) (wronskian (C.D d.1) (C.P x)) (wronskian (C.D d.1) (C.Q x))

/-- Actual prime-conditioned selector tail in one fixed pair subclass.
The explicit hbase is a lower bound in this identical progression
and top-digit chart; it is not replaced by a full-box prime count. -/
theorem source_selector_fourier_tail (C : Chart F p)
    (ψ₀ : AddChar F ℂ) (hψ₀ : ψ₀≠0) {ε : F} (hε : ε≠0)
    (hq : 3≤Fintype.card F) (hwide : C.s≤2*C.sd)
    (hbase : inverseUnitFactor C.I C.hI/(2*(C.s : ℝ)) ≤
      𝔼 d : C.DBox, primeChartIndicator C.Dₐ.1 C.I d)
    (sel : F[X] → F[X] → F[X] → ℂ) (hSel : ∀ D P Q, ‖sel D P Q‖≤1)
    (S : Finset (AddChar C.XBox ℂ)) {T : ℕ} (hT : 1≤T)
    (hRank : ∀ ψ ∈ S, ∃ w : C.XBox →ₗ[F] F, (∀ x, ψ x=ψ₀ (w x)) ∧
      T ≤ (boxHankelMatrix w (C.I^p) C.matrix_atom_cap).rank) :
    ∑ ψ ∈ S, ‖fourier (averageSelector C sel) ψ‖^2 ≤
      16*((T+1 : ℕ) : ℝ)^2/(Fintype.card F : ℝ)^T := by
  let g (d : C.PrimeD) (x : C.XBox) :=
    sel (C.D d.1) (wronskian (C.D d.1) (C.P x)) (wronskian (C.D d.1) (C.Q x))
  let φ (d : C.PrimeD) : C.YBox →+ C.XBox := C.periodMap d.1 ε
  have hper (d : C.PrimeD) (x : C.XBox) (Y : C.YBox) :
      g d (x+φ d Y)=g d x := selector_periodic C sel d.1 ε x Y
  refine period_average_fourier_tail φ g (fun _ _ => hSel _ _ _) hper S (by positivity) ?_
  intro ψ hψ
  obtain ⟨w,hw,hR⟩ := hRank ψ hψ
  let w' := extendBoxFunctional w
  let r := (boxHankelMatrix w (C.I^p) C.matrix_atom_cap).rank
  have hbound := primeChart_annihilation_le_rank_square (c := C.cy) C.Dₐ C.I C.hI C.hs0 C.mult_D_degree_cap
    hwide ψ₀ hψ₀ w' hε hbase
  have he : (hankelMatrix w' (C.I^p) p C.sd C.cy).rank=r :=
    congrArg Matrix.rank (hankelMatrix_extendBox w (C.I^p) C.matrix_atom_cap)
  rw [he] at hbound
  have hp (d : C.PrimeD) (Y : C.YBox) : φ d Y=C.periodMap d.1 ε Y := rfl
  simp only [hp,prime_subtype_annihilation_eq_ratio C ψ₀ ψ w hw ε]
  refine hbound.trans ?_
  have hq' : 3 ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq
  simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left
    (rank_square_factor_antitone hq' hT hR) (by norm_num : (0 : ℝ)≤16)

end PrimeTail

end

end OddTwin.DoubleEmptySelectorTail
