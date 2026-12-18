module

public import OddTwin.Core.PrimeJetRealBoundary
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Tactic

/-! Fixed-conductor and fixed-top-window Fourier inversion.
Nothing here is uniform in growing ray data. -/

@[expose] public section

open scoped BigOperators Polynomial Classical Topology
open Polynomial Finset Filter
open OddTwin.PrimeJetRayLabels OddTwin.PrimeJetRayMoments OddTwin.PrimeJetInverseRoots
open OddTwin.PrimeJetMomentBounds OddTwin.PrimeJetRealBoundary

namespace OddTwin.PrimeJetFixedClass

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-- Normalized prime-power moment for fixed ray data. -/
def normalizedMoment (I : F[X]) {h : ℕ} (χ : RayGroup I h →* ℂ) (n : ℕ) : ℂ :=
  rayPrimeMoment I χ n/(Fintype.card F : ℂ)^n

theorem tendsto_normalized_nonprincipal {I : F[X]} (hI : I.Monic)
    {h : ℕ} {χ : RayGroup I h →* ℂ} (hχ : χ≠1) :
    Tendsto (normalizedMoment I χ) atTop (𝓝 0) := by
  let S := (rayLPolynomial χ).reverse.roots
  let q := (Fintype.card F : ℂ)
  have hq : 0 < (Fintype.card F : ℝ) := by positivity
  have hsum (T : Multiset ℂ) (hT : ∀ a ∈ T, ‖a‖<(Fintype.card F : ℝ)) :
      Tendsto (fun n : ℕ => (T.map fun a => (a/q)^n).sum) atTop (𝓝 0) := by
    induction T using Multiset.induction_on with
    | empty => simp
    | cons a T ih =>
      have hA : ‖a/q‖<1 := by
        rw [norm_div,show ‖q‖=(Fintype.card F : ℝ) from Complex.norm_natCast _]
        exact (div_lt_one hq).mpr (hT a (Multiset.mem_cons_self _ _))
      have hzero := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hA
      have hRest := ih fun b hb => hT b (Multiset.mem_cons_of_mem hb)
      simpa only [Multiset.map_cons,Multiset.sum_cons,add_zero] using hzero.add hRest
  have hs := (hsum S (fun a ha => norm_rayInverseRoot_lt hI hχ ha)).neg
  simp only [neg_zero] at hs
  refine hs.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [normalizedMoment,rayPrimeMoment_eq_inverseRoot_power_sum hI hχ,neg_div]
  congr 1
  change (S.map fun a => (a/q)^(k+1)).sum=(S.map fun a => a^(k+1)).sum/q^(k+1)
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
      rw [Multiset.map_cons,Multiset.sum_cons,Multiset.map_cons,Multiset.sum_cons,ih,add_div,div_pow]

theorem tendsto_normalized_principal {I : F[X]} (hI : I.Monic) {h : ℕ} :
    Tendsto (normalizedMoment I (1 : RayGroup I h →* ℂ)) atTop (𝓝 1) := by
  let q := (Fintype.card F : ℂ)
  let r := 1/(Fintype.card F : ℝ)
  let e (n : ℕ) := (omittedFrobeniusDegrees I n : ℂ)/q^n
  have hq : 0 < (Fintype.card F : ℝ) := by positivity
  have hq1 : 1 < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hq0 : q≠0 := by dsimp only [q]; exact_mod_cast Fintype.card_ne_zero
  have hr0 : 0≤r := by positivity
  have hr1 : r<1 := (div_lt_one hq).mpr hq1
  have hEt : Tendsto e atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (g := fun n : ℕ => (I.natDegree : ℝ)*r^n) (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      have hE : (omittedFrobeniusDegrees I n : ℝ) ≤ I.natDegree := by
        exact_mod_cast omittedFrobeniusDegrees_le hI.ne_zero hn
      show ‖e n‖ ≤ (I.natDegree : ℝ)*r^n
      dsimp only [e,q]
      rw [norm_div,norm_pow,Complex.norm_natCast,Complex.norm_natCast]
      have hR : r^n=1/(Fintype.card F : ℝ)^n := by dsimp only [r]; rw [div_pow,one_pow]
      rw [hR,div_eq_mul_inv,one_div]
      exact mul_le_mul_of_nonneg_right hE (inv_nonneg.mpr (pow_nonneg hq.le _))
    · simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul
        (I.natDegree : ℝ)
  have hMain := (tendsto_const_nhds (x := (1 : ℂ))).sub hEt
  simp only [sub_zero] at hMain
  refine hMain.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [normalizedMoment,rayPrimeMoment_principal hn,sub_div,div_self (pow_ne_zero _ hq0)]

/-- Treat an additive character of a finite multiplicative group as
an ordinary multiplicative character on that group. -/
def rayCharOfAddChar {G : Type*} [CommGroup G] (ψ : AddChar (Additive G) ℂ) : G →* ℂ where
  toFun a := ψ (Additive.ofMul a)
  map_one' := ψ.map_zero_eq_one
  map_mul' a b := ψ.map_add_eq_mul (Additive.ofMul a) (Additive.ofMul b)

@[simp] theorem rayCharOfAddChar_zero {G : Type*} [CommGroup G] :
    rayCharOfAddChar (0 : AddChar (Additive G) ℂ)=1 := by
  ext a
  rfl

theorem rayCharOfAddChar_eq_one_iff {G : Type*} [CommGroup G] (ψ : AddChar (Additive G) ℂ) :
    rayCharOfAddChar ψ=1 ↔ ψ=0 := by
  constructor
  · intro h
    apply DFunLike.ext
    intro a
    change rayCharOfAddChar ψ (Additive.toMul a)=1
    rw [h,MonoidHom.one_apply]
  · rintro rfl
    exact rayCharOfAddChar_zero

theorem sum_rayChars_eq_ite {G : Type*} [CommGroup G] [Fintype G] (x a : G) :
    ∑ ψ : AddChar (Additive G) ℂ, rayCharOfAddChar ψ (x*a⁻¹) =
      if x=a then (Fintype.card G : ℂ) else 0 := by
  change (∑ ψ : AddChar (Additive G) ℂ, ψ (Additive.ofMul (x*a⁻¹))) = _
  rw [AddChar.sum_apply_eq_ite,Fintype.card_additive]
  have he : (Additive.ofMul (x*a⁻¹) : Additive G)=0 ↔ x=a := by
    change x*a⁻¹=1 ↔ x=a
    exact mul_inv_eq_one
  simp only [he]

/-- Label predicate for a prime power; a prime dividing I has
no reduced ray label. -/
def primePowerInClass (I : F[X]) {h : ℕ} (g : RayGroup I h) (P : F[X]) (k : ℕ) : Prop :=
  ∃ hP : P.Monic ∧ IsCoprime I P, (rayLabel I h ⟨P,hP⟩)^k=g

/-- The weighted class count of all prime powers, including proper
powers, obtained from the complete Frobenius-prime directory. -/
def rayClassMoment (I : F[X]) {h : ℕ} (g : RayGroup I h) (n : ℕ) : ℕ :=
  ∑ P ∈ completePrimes F n,
    if primePowerInClass I g P (n/P.natDegree) then P.natDegree else 0

@[instance_reducible]
def genericDualFintype (G : Type*) [CommGroup G] [Finite G] :
    Fintype (AddChar (Additive G) ℂ) := inferInstance

local instance rayDualFintype {I : F[X]} {h : ℕ} [Finite (RayGroup I h)] :
    Fintype (AddChar (Additive (RayGroup I h)) ℂ) :=
  genericDualFintype (RayGroup I h)

/-- Exact orthogonality inversion on the fixed ray class group. -/
theorem rayClassMoment_inversion {I : F[X]} {h n : ℕ} [Fintype (RayGroup I h)]
    (g : RayGroup I h) (hn : 0<n) :
    (Fintype.card (RayGroup I h) : ℂ)*(rayClassMoment I g n : ℂ) =
      ∑ ψ : AddChar (Additive (RayGroup I h)) ℂ,
        rayCharOfAddChar ψ g⁻¹*rayPrimeMoment I (h := h) (rayCharOfAddChar (G := RayGroup I h) ψ) n := by
  symm
  let G := RayGroup I h
  let N := (Fintype.card G : ℂ)
  let S := completePrimes F n
  simp only [rayPrimeMoment_eq_complete_sum _ hn,mul_sum,rayClassMoment,Nat.cast_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro P hP
  obtain ⟨hm,_,hd⟩ := (mem_completePrimes hn).mp hP
  let k := n/P.natDegree
  have hk : k≠0 := by
    intro he
    have hh := Nat.div_mul_cancel hd
    change k*P.natDegree=n at hh
    rw [he,zero_mul] at hh
    exact hn.ne' hh.symm
  change (∑ ψ : AddChar (Additive G) ℂ,
    rayCharOfAddChar (G := G) ψ g⁻¹*((P.natDegree : ℂ)*rayPrimeValue I (h := h) (rayCharOfAddChar (G := G) ψ) P^k)) =
      N*(if primePowerInClass I g P k then P.natDegree else 0 : ℕ)
  by_cases hc : IsCoprime I P
  · let a := (rayLabel I h ⟨P,hm,hc⟩)^k
    have he : primePowerInClass I g P k ↔ a=g := by
      constructor
      · rintro ⟨_,hp⟩
        exact hp
      · intro hp
        exact ⟨⟨hm,hc⟩,hp⟩
    have hr : P.Monic ∧ IsCoprime I P := ⟨hm,hc⟩
    simp only [rayPrimeValue,dite_eq_left hr,← map_pow,he,Nat.cast_ite,Nat.cast_zero]
    calc
      _ = (P.natDegree : ℂ) * ∑ ψ : AddChar (Additive G) ℂ, rayCharOfAddChar ψ (a*g⁻¹) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro ψ _
        have ha' : rayLabel I h ((⟨P,hr⟩ : reducedMonics I)^k) = a :=
          map_pow (rayLabel I h) _ _
        rw [map_mul,ha']
        ring
      _ = _ := by
        have hsum := sum_rayChars_eq_ite (G := G) a g
        rw [hsum]
        split <;> ring
  · have he : ¬primePowerInClass I g P k := fun ⟨hP,_⟩ => hc hP.2
    simp [rayPrimeValue,hc,hk,he]

/-- The normalized weighted prime-power count of every individual
fixed ray class tends to 1 after multiplying by the group size. -/
theorem tendsto_normalized_rayClassMoment {I : F[X]} (hI : I.Monic)
    {h : ℕ} (g : RayGroup I h) :
    Tendsto (fun n : ℕ => (Nat.card (RayGroup I h) : ℂ)*(rayClassMoment I g n : ℂ)/
      (Fintype.card F : ℂ)^n) atTop (𝓝 1) := by
  let G := RayGroup I h
  let : Fintype G := rayGroupFintype hI h
  let : Finite (Additive G) := Finite.of_equiv G Additive.ofMul
  let u (ψ : AddChar (Additive G) ℂ) (n : ℕ) :=
    rayCharOfAddChar ψ g⁻¹*normalizedMoment I (h := h) (rayCharOfAddChar (G := G) ψ) n
  have hEach (ψ : AddChar (Additive G) ℂ) :
      Tendsto (u ψ) atTop (𝓝 (if ψ=0 then 1 else 0)) := by
    by_cases he : ψ=0
    · subst ψ
      simp only [u,rayCharOfAddChar_zero,MonoidHom.one_apply,one_mul,ite_true]
      exact tendsto_normalized_principal hI
    · rw [ite_eq_right he]
      have hψ : (rayCharOfAddChar (G := G) ψ : G →* ℂ)≠1 := fun heq => he ((rayCharOfAddChar_eq_one_iff (G := G) ψ).mp heq)
      simpa only [mul_zero] using (tendsto_normalized_nonprincipal hI hψ).const_mul (rayCharOfAddChar ψ g⁻¹)
  have hsum (S : Finset (AddChar (Additive G) ℂ)) :
      Tendsto (fun n => ∑ ψ ∈ S, u ψ n) atTop (𝓝 (∑ ψ ∈ S, if ψ=0 then 1 else 0)) := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert ψ S hψ ih =>
      simp only [sum_insert hψ]
      exact (hEach ψ).add ih
  have ht := hsum univ
  simp only [sum_ite_eq',mem_univ,ite_true] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  change (∑ ψ : AddChar (Additive G) ℂ, u ψ n) =
      (Nat.card G : ℂ)*(rayClassMoment I g n : ℂ)/(Fintype.card F : ℂ)^n
  rw [Nat.card_eq_fintype_card,rayClassMoment_inversion g hn,sum_div]
  exact sum_congr rfl (fun _ _ => by simp only [u,normalizedMoment,mul_div_assoc])

/-- The actual degree-n prime labels, without proper prime powers. -/
def classPrimeSet (I : F[X]) {h : ℕ} (g : RayGroup I h) (n : ℕ) : Finset F[X] :=
  (completePrimes F n).filter (fun P => P.natDegree=n ∧ primePowerInClass I g P 1)

private theorem proper_divisor_le_half {d n : ℕ} (hn : 0<n) (hd : d∣n) (hne : d≠n) :
    d≤n/2 := by
  obtain ⟨k,hk⟩ := hd
  have h0 : k≠0 := by intro he; simp [he,hn.ne'] at hk
  have h1 : k≠1 := by intro he; simp [he,hne.symm] at hk
  have hle : 2≤k := by omega
  exact (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
    ((Nat.mul_le_mul_left d hle).trans_eq hk.symm)

private theorem geom_degrees_le (q m : ℕ) (hq : 2≤q) :
    (∑ d ∈ Icc 1 m, q^d) ≤ q^(m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hI : Icc 1 (m+1)=insert (m+1) (Icc 1 m) := by
        ext d
        simp only [mem_Icc,mem_insert]
        omega
      rw [hI,sum_insert (show m+1 ∉ Icc 1 m by simp)]
      calc
        _ ≤ q^(m+1)+q^(m+1) := add_le_add le_rfl ih
        _ = q^(m+1)*2 := by ring
        _ ≤ _ := by rw [pow_succ]; exact Nat.mul_le_mul_left _ hq

/-- Discarding proper prime powers costs at most q^(floor(n/2)+1),
independently of the ray label. -/
theorem rayClassMoment_le_prime_part {I : F[X]} {h n : ℕ} (g : RayGroup I h) (hn : 0<n) :
    rayClassMoment I g n ≤ n*(classPrimeSet I g n).card+Fintype.card F^(n/2+1) := by
  let S := completePrimes F n
  let w (P : F[X]) := if primePowerInClass I g P (n/P.natDegree) then P.natDegree else 0
  let B := S.filter (fun P => P.natDegree≠n)
  have hMain : ∑ P ∈ S.filter (fun P => P.natDegree=n), w P = n*(classPrimeSet I g n).card := by
    calc
      _ = ∑ P ∈ S.filter (fun P => P.natDegree=n), if primePowerInClass I g P 1 then n else 0 := by
        apply sum_congr rfl
        intro P hP
        have h := (mem_filter.mp hP).2
        simp only [w,h,Nat.div_self hn]
      _ = _ := by
        rw [← sum_filter]
        have hSet : (S.filter (fun P => P.natDegree=n)).filter (fun P => primePowerInClass I g P 1) =
            classPrimeSet I g n := by ext P; simp [S,classPrimeSet,and_assoc]
        rw [hSet,sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm]
  have hMap (P : F[X]) (hP : P ∈ B) : P.natDegree ∈ Icc 1 (n/2) := by
    obtain ⟨hp,hne⟩ := mem_filter.mp hP
    obtain ⟨_,hi,hd⟩ := (mem_completePrimes hn).mp hp
    exact mem_Icc.mpr ⟨hi.natDegree_pos,proper_divisor_le_half hn hd hne⟩
  have hSmall : (∑ P ∈ B, P.natDegree) ≤ ∑ d ∈ Icc 1 (n/2), Fintype.card F^d := by
    rw [← sum_fiberwise_of_maps_to hMap]
    apply sum_le_sum
    intro d hd
    let T := B.filter (fun P => P.natDegree=d)
    have hc : T.card ≤ Nat.card (OddTwin.P F d) := by
      let e (P : T) : OddTwin.P F d := by
        obtain ⟨hp,hd⟩ := mem_filter.mp P.2
        obtain ⟨hm,hi,_⟩ := (mem_completePrimes hn).mp (mem_filter.mp hp).1
        exact ⟨P.1,⟨hm,hd⟩,hi⟩
      have hb : Function.Injective e := fun a b h => Subtype.ext (congrArg (fun x : OddTwin.P F d => x.1) h)
      let : Finite (OddTwin.P F d) := Finite.of_injective
        (fun x : OddTwin.P F d => (⟨x.1,x.2.1⟩ : M F d))
        (fun a b h => Subtype.ext (congrArg (fun x : M F d => x.1) h))
      simpa only [Nat.card_eq_fintype_card (α := T),Fintype.card_coe] using Nat.card_le_card_of_injective e hb
    change (∑ P ∈ T, P.natDegree) ≤ Fintype.card F^d
    have he : (∑ P ∈ T, P.natDegree)=T.card*d := by
      rw [show (∑ P ∈ T, P.natDegree)=∑ _P ∈ T, d from sum_congr rfl
        (fun P hP => (mem_filter.mp hP).2),sum_const,nsmul_eq_mul,Nat.cast_id]
    rw [he]
    exact (Nat.mul_le_mul_right _ hc).trans
      (OddTwin.MinimalPrimeStrip.card_monic_primes_mul_degree_le d (mem_Icc.mp hd).1)
  calc
    _ = (∑ P ∈ S.filter (fun P => P.natDegree=n), w P) + ∑ P ∈ B, w P :=
      (sum_filter_add_sum_filter_not S (fun P => P.natDegree=n) w).symm
    _ ≤ n*(classPrimeSet I g n).card+∑ P ∈ B, P.natDegree := by
      rw [hMain]
      apply add_le_add le_rfl
      apply sum_le_sum
      intro P _
      dsimp only [w]
      split <;> omega
    _ ≤ _ := add_le_add le_rfl (hSmall.trans (geom_degrees_le _ _ Fintype.one_lt_card))

/-- A fixed multiplier times the normalized proper-power bound
vanishes. This estimate does not cover a growing class group. -/
theorem tendsto_fixed_proper_power_tail (C : ℝ) {q : ℝ} (hq : 1<q) :
    Tendsto (fun n : ℕ => C*q^(n/2+1)/q^n) atTop (𝓝 0) := by
  have hQ : 0<q := zero_lt_one.trans hq
  have hN : Tendsto (fun n : ℕ => n-n/2) atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop (2*k)] with n hn
    omega
  have hR := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hQ.le)
    ((inv_lt_one₀ hQ).mpr hq)).comp hN
  have hM := hR.const_mul (C*q)
  simp only [mul_zero] at hM
  apply hM.congr
  intro n
  change C*q*q⁻¹^(n-n/2)=C*q^(n/2+1)/q^n
  have he : n/2+(n-n/2)=n := Nat.add_sub_of_le (Nat.div_le_self _ _)
  have he' : q^(n/2)*q^(n-n/2)=q^n := by rw [← pow_add,he]
  rw [inv_pow,pow_succ,← he']
  field_simp

/-- Eventual same-class prime lower for a fixed monic modulus and
fixed number of top digits, simultaneously for all its admissible
labels. The threshold may depend on the full fixed ray data. -/
theorem eventually_fixed_class_prime_lower {I : F[X]} (hI : I.Monic) (h : ℕ) :
    ∃ N : ℕ, ∀ n≥N, ∀ g : RayGroup I h,
      Fintype.card F^n ≤ 2*(Nat.card (RayGroup I h)*n*(classPrimeSet I g n).card) := by
  let G := RayGroup I h
  let : Finite G := (rayGroupFintype hI h).finite
  let C₀ := (Nat.card G : ℝ)
  let q := (Fintype.card F : ℝ)
  have hq : 0<q := by positivity
  have hq1 : 1<q := by dsimp only [q]; exact_mod_cast Fintype.one_lt_card (α := F)
  have hC : 0≤C₀ := by positivity
  have hEach (g : G) : ∀ᶠ n : ℕ in atTop,
      (3/4 : ℝ) < C₀*(rayClassMoment I g n : ℝ)/q^n := by
    have hL := (Complex.continuous_re.tendsto (1 : ℂ)).comp (tendsto_normalized_rayClassMoment hI g)
    have he : Tendsto (fun n : ℕ => C₀*(rayClassMoment I g n : ℝ)/q^n) atTop (𝓝 1) := by
      dsimp only [Function.comp_def] at hL
      simp only [← Nat.cast_pow,Complex.div_natCast_re,Complex.mul_re,Complex.natCast_re,
        Complex.natCast_im,zero_mul,sub_zero,Complex.one_re] at hL
      simpa only [Nat.cast_pow,C₀,q] using hL
    exact he.eventually (Ioi_mem_nhds (by norm_num : (3/4 : ℝ)<1))
  have hAll := eventually_all.mpr hEach
  have hTail := (tendsto_fixed_proper_power_tail C₀ hq1).eventually
    (Iio_mem_nhds (by norm_num : (0 : ℝ)<1/4))
  apply eventually_atTop.mp
  filter_upwards [eventually_gt_atTop (0 : ℕ),hAll,hTail] with n hn hL hU
  intro g
  have hh : (rayClassMoment I g n : ℝ) ≤ (n : ℝ)*((classPrimeSet I g n).card : ℝ)+q^(n/2+1) := by
    dsimp only [q]
    exact_mod_cast rayClassMoment_le_prime_part g hn
  have hCast := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hh (pow_nonneg hq.le n)) hC
  have hqN : 0<q^n := pow_pos hq _
  have he : (1/2 : ℝ) ≤ C₀*(n : ℝ)*((classPrimeSet I g n).card : ℝ)/q^n := by
    have hCast' : C₀*(rayClassMoment I g n : ℝ)/q^n ≤
        C₀*(n : ℝ)*((classPrimeSet I g n).card : ℝ)/q^n+C₀*q^(n/2+1)/q^n := by
      calc
        _ = C₀*((rayClassMoment I g n : ℝ)/q^n) := by ring
        _ ≤ _ := hCast
        _ = _ := by ring
    exact le_of_lt (by linarith [hL g,hU])
  have hh' := (le_div_iff₀ hqN).mp he
  have hfin : q^n ≤ 2*(C₀*(n : ℝ)*((classPrimeSet I g n).card : ℝ)) := by linarith
  dsimp only [q,C₀,G] at hfin
  exact_mod_cast hfin

end

end OddTwin.PrimeJetFixedClass
