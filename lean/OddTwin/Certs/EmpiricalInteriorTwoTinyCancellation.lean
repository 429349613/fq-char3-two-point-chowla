module

public import OddTwin.Certs.EmpiricalInteriorParityRegion
import Mathlib.Tactic

/-! Exact cancellation across literal merged degree cells in the
actual ordered-union square. A complement with two small factors
in a single affine ramp interval gives a second finite difference. -/

@[expose] public section

namespace OddTwin.Certs.Quadrature.OrderedUnion.Empirical.InteriorTwoTinyCancellation

open Finset OddTwin.Mark OddTwin.AsymmetricRough SelectedBand UniversalBridge
open scoped BigOperators Classical

noncomputable section

/-- The original marked prime, two tiny factors, and one long factor. -/
def rightLabels (u s t D : ℝ) : Fin 4 → ℝ := ![u,s,t,D]

private theorem rightLabels_nonneg {u s t D : ℝ}
    (hu : 0≤u) (hs : 0≤s) (ht : 0≤t) (hD : 0≤D) :
    ∀ i, 0≤rightLabels u s t D i := by
  intro i
  fin_cases i <;> assumption

private theorem mass_mono_nonneg {α : Type*} {w : α→ℝ} (hw : ∀ a,0≤w a)
    {S T : Finset α} (hST : S⊆T) : mass w S≤mass w T :=
  sum_le_sum_of_subset_of_nonneg hST (fun a _ _=>hw a)

private theorem ramp_zero (h Δ x : ℝ) (hx : h≤x) : sieveRamp h Δ x=0 := by
  simp [sieveRamp,max_eq_left (sub_nonpos.2 hx)]

private theorem ramp_one (h Δ x : ℝ) (hΔ : 0<Δ) (hx : x+Δ≤h) :
    sieveRamp h Δ x=1 := by
  have h0 : 0≤h-x := by linarith
  unfold sieveRamp
  rw [max_eq_right h0,min_eq_left]
  exact (le_div_iff₀ hΔ).2 (by linarith)

private theorem ramp_affine (Δ x : ℝ) (hΔ : 0<Δ) (hx : 0≤x) (hx' : x≤Δ) :
    sieveRamp Δ Δ x=1-x/Δ := by
  rw [sieveRamp,max_eq_right (sub_nonneg.2 hx'),min_eq_right,sub_div,div_self hΔ.ne']
  exact (div_le_iff₀ hΔ).2 (by linarith)

/-- At the first layer the opposite differences are exactly equal.
Later layers instead vanish by ordinary sign pairing on the plateau. -/
theorem first_layer_opposite_differences (Δ s t : ℝ) (hΔ : 0<Δ)
    (hs : 0≤s) (ht : 0≤t) (hst : s+t≤Δ) :
    sieveRamp Δ Δ 0-sieveRamp Δ Δ s =
      sieveRamp Δ Δ t-sieveRamp Δ Δ (s+t) := by
  rw [ramp_affine Δ 0 hΔ (by norm_num) hΔ.le,
    ramp_affine Δ s hΔ hs (by linarith),
    ramp_affine Δ t hΔ ht (by linarith),
    ramp_affine Δ (s+t) hΔ (by linarith) hst]
  ring

private theorem small_subset_sum_eq (u s t D H Δ : ℝ) :
    (∑ L∈({1,2}:Finset (Fin 4)).powerset,layerCoeff (rightLabels u s t D) H Δ L) =
      sieveRamp H Δ 0-sieveRamp H Δ s-sieveRamp H Δ t+sieveRamp H Δ (s+t) := by
  have hp : ({1,2}:Finset (Fin 4)).powerset={∅,{1},{2},{1,2}} := by decide
  rw [hp]
  have h₁ : (∅ : Finset (Fin 4))∉({{1},{2},{1,2}} : Finset (Finset (Fin 4))) := by decide
  have h₂ : ({1} : Finset (Fin 4))∉({{2},{1,2}} : Finset (Finset (Fin 4))) := by decide
  have h₃ : ({2} : Finset (Fin 4))∉({{1,2}} : Finset (Finset (Fin 4))) := by decide
  have h₄ : (1 : Fin 4)∉({2}:Finset (Fin 4)) := by decide
  rw [sum_insert h₁,sum_insert h₂,sum_insert h₃,sum_singleton]
  simp only [layerCoeff,mobiusSign,mass,sum_empty,card_empty,pow_zero,one_mul,sum_singleton,
    card_singleton,pow_one,neg_one_mul,sum_insert h₄,card_insert_of_notMem h₄]
  norm_num [rightLabels]
  ring

/-- In the genuine right complementary subset sum, all subsets
containing the long factor vanish; the other four cancel. -/
theorem two_tiny_layer_zero (u s t D H Δ : ℝ)
    (hu : 0≤u) (hs : 0≤s) (ht : 0≤t) (hD : H≤D) (hΔ : 0<Δ)
    (hst : s+t≤Δ) (hH : H=Δ ∨ Δ+s+t≤H) :
    (∑ L∈(({0}:Finset (Fin 4))ᶜ).powerset,layerCoeff (rightLabels u s t D) H Δ L)=0 := by
  classical
  let w := rightLabels u s t D
  let S : Finset (Fin 4) := {1,2}
  let T : Finset (Fin 4) := ({0}:Finset (Fin 4))ᶜ
  have hD0 : 0≤D := by
    rcases hH with rfl|h₁ <;> linarith
  have hw := rightLabels_nonneg hu hs ht hD0
  have hST : S⊆T := by
    dsimp [S,T]
    decide
  have hzero (L : Finset (Fin 4)) (hL : L∈T.powerset) (hLS : L∉S.powerset) :
      layerCoeff w H Δ L=0 := by
    have h3 : (3:Fin 4)∈L := by
      by_contra hn
      apply hLS
      apply mem_powerset.2
      intro i hi
      have hi' := mem_powerset.1 hL hi
      fin_cases i
      · simp [T] at hi'
      · simp [S]
      · simp [S]
      · exact (hn hi).elim
    have hmass : D≤mass w L :=
      Finset.single_le_sum (f:=w) (fun a _=>hw a) h3
    simp only [layerCoeff,ramp_zero H Δ _ (hD.trans hmass),mul_zero]
  change ∑ L∈T.powerset,layerCoeff w H Δ L=0
  rw [←sum_subset (powerset_mono.mpr hST) hzero,small_subset_sum_eq]
  rcases hH with hEq|h₂
  · rw [hEq]
    linarith [first_layer_opposite_differences Δ s t hΔ hs ht hst]
  · rw [ramp_one H Δ _ hΔ (by linarith : 0+Δ≤H),
      ramp_one H Δ _ hΔ (by linarith : s+Δ≤H),
      ramp_one H Δ _ hΔ (by linarith : t+Δ≤H),
      ramp_one H Δ _ hΔ (by linarith : s+t+Δ≤H)]
    norm_num

private theorem original_u_mark_unique {u s t D : ℝ}
    (hs : 0<s) (ht : 0<t) (hsmall : s+t<u) (hlong : u<D) (U : Finset (Fin 4)) :
    mass (rightLabels u s t D) U=u ↔ U={0} := by
  classical
  let w := rightLabels u s t D
  have hu : 0<u := by linarith
  have hw := rightLabels_nonneg hu.le hs.le ht.le (by linarith : 0≤D)
  constructor
  · intro he
    have h3 : (3:Fin 4)∉U := by
      intro h3
      have hle : D≤mass w U := Finset.single_le_sum (f:=w) (fun a _=>hw a) h3
      change mass w U=u at he
      linarith
    have h0 : (0:Fin 4)∈U := by
      by_contra h0
      have hsub : U⊆({1,2}:Finset (Fin 4)) := by
        intro i hi
        fin_cases i
        · exact (h0 hi).elim
        · simp
        · simp
        · exact (h3 hi).elim
      have hle : mass w U≤s+t := (mass_mono_nonneg hw hsub).trans
        (by norm_num [w,rightLabels,mass] : mass w ({1,2}:Finset (Fin 4))≤s+t)
      change mass w U=u at he
      linarith
    have h1 : (1:Fin 4)∉U := by
      intro h1
      have hsub : ({0,1}:Finset (Fin 4))⊆U := by
        intro i hi
        rcases mem_insert.1 hi with rfl|hi
        · exact h0
        · exact (mem_singleton.1 hi).symm ▸ h1
      have hle : u+s≤mass w U :=
        (by norm_num [w,rightLabels,mass] : u+s≤mass w ({0,1}:Finset (Fin 4))).trans
          (mass_mono_nonneg hw hsub)
      change mass w U=u at he
      linarith
    have h2 : (2:Fin 4)∉U := by
      intro h2
      have hsub : ({0,2}:Finset (Fin 4))⊆U := by
        intro i hi
        rcases mem_insert.1 hi with rfl|hi
        · exact h0
        · exact (mem_singleton.1 hi).symm ▸ h2
      have hle : u+t≤mass w U :=
        (by norm_num [w,rightLabels,mass] : u+t≤mass w ({0,2}:Finset (Fin 4))).trans
          (mass_mono_nonneg hw hsub)
      change mass w U=u at he
      linarith
    ext i
    fin_cases i <;> simp [h0,h1,h2,h3]
  · rintro rfl
    simp [mass,rightLabels]

private theorem other_mark_weight_zero {u s t D : ℝ} (hs : 0<s) (ht : 0<t)
    (hsmall : s+t<u) (hlong : u<D) {U : Finset (Fin 4)} (hU : U≠{0}) (f : ℝ→ℝ) :
    markWeight (rightLabels u s t D) ({u}:Set ℝ) f U=0 := by
  unfold markWeight
  exact ite_eq_right (fun hp=>hU ((original_u_mark_unique hs ht hsmall hlong U).1 hp))

/-- The original mark contribution for this factor type vanishes
after the actual two-layer square, without any averaging or signs
of different polynomial pairs being identified. -/
theorem two_tiny_original_cross_zero (u s t D H J Δ : ℝ) (f : ℝ→ℝ)
    (hs : 0<s) (ht : 0<t) (hsmall : s+t<u) (hlong : u<D)
    (hDH : H≤D) (_hDJ : J≤D) (hΔ : 0<Δ) (hst : s+t≤Δ)
    (hH : H=Δ ∨ Δ+s+t≤H) (_hJ : J=Δ ∨ Δ+s+t≤J) :
    originalCrossMark (rightLabels u s t D) ({u}:Set ℝ) f H J Δ=0 := by
  classical
  unfold originalCrossMark
  rw [sum_eq_single_of_mem ({0}:Finset (Fin 4)) (mem_univ _)]
  · rw [two_tiny_layer_zero u s t D H Δ (by linarith) hs.le ht.le hDH hΔ hst hH]
    ring
  · intro U _ hU
    rw [other_mark_weight_zero hs ht hsmall hlong hU,zero_mul,zero_mul]

set_option maxHeartbeats 450000 in
/-- Removing all unions lying outside the little degree rectangle
or on the short-row side does not disturb the cancellation. This
is the source's exact merged-union coefficient with its residual sign. -/
theorem two_tiny_failed_degree_cells_cancel (u s t D H J Δ m lo hi : ℝ) (f : ℝ→ℝ)
    (hs : 0<s) (ht : 0<t) (hsmall : s+t<u) (hlong : u<D)
    (hDH : H≤D) (hDJ : J≤D) (hΔ : 0<Δ) (hst : s+t≤Δ)
    (hH : H=Δ ∨ Δ+s+t≤H) (hJ : J=Δ ∨ Δ+s+t≤J)
    (hlo : lo≤u) (hhi : u+s+t≤hi) (hm : 1≤m+2*u) :
    let w := rightLabels u s t D
    (∑ V : Finset (Fin 4), if (lo≤mass w V ∧ mass w V≤hi) ∧ 1≤m+2*mass w V then
      originalCrossUnionCoeff w ({u}:Set ℝ) f H J Δ V*mobiusSign Vᶜ else 0)=0 := by
  classical
  let w := rightLabels u s t D
  have hw := rightLabels_nonneg (by linarith : 0≤u) hs.le ht.le (by linarith : 0≤D)
  have hz (V : Finset (Fin 4)) (hn : (0:Fin 4)∉V ∨ (3:Fin 4)∈V) :
      originalCrossUnionCoeff w ({u}:Set ℝ) f H J Δ V=0 := by
    unfold originalCrossUnionCoeff
    refine sum_eq_zero (fun U hU=>?_ )
    by_cases hU0 : U=({0}:Finset (Fin 4))
    · subst U
      have h0 : (0:Fin 4)∈V := mem_powerset.1 hU (mem_singleton_self _)
      have h3 : (3:Fin 4)∈V := hn.resolve_left (fun h=>h h0)
      have h3' : (3:Fin 4)∈V\{0} := mem_sdiff.2 ⟨h3,by decide⟩
      rw [double_selection_above_both_heights_zero w H J Δ _ (3:Fin 4) h3' hw hDH hDJ,
        mul_zero,zero_mul]
    · rw [other_mark_weight_zero hs ht hsmall hlong hU0,zero_mul,zero_mul]
  have hpoint (V : Finset (Fin 4)) :
      (if (lo≤mass w V ∧ mass w V≤hi) ∧ 1≤m+2*mass w V then
        originalCrossUnionCoeff w ({u}:Set ℝ) f H J Δ V*mobiusSign Vᶜ else 0) =
        originalCrossUnionCoeff w ({u}:Set ℝ) f H J Δ V*mobiusSign Vᶜ := by
    by_cases h0 : (0:Fin 4)∈V
    · by_cases h3 : (3:Fin 4)∈V
      · simp only [hz V (.inr h3),zero_mul,ite_self]
      · have hsub : V⊆({0,1,2}:Finset (Fin 4)) := by
          intro i hi
          fin_cases i <;> simp_all
        have hI : u≤mass w V := Finset.single_le_sum (f:=w) (fun a _=>hw a) h0
        have hII : mass w V≤u+s+t := (mass_mono_nonneg hw hsub).trans
          (by norm_num [w,rightLabels,mass]; linarith :
            mass w ({0,1,2}:Finset (Fin 4))≤u+s+t)
        exact ite_eq_left ⟨⟨hlo.trans hI,hII.trans hhi⟩,by linarith⟩
    · simp only [hz V (.inl h0),zero_mul,ite_self]
  change (∑ V : Finset (Fin 4), if (lo≤mass w V ∧ mass w V≤hi) ∧ 1≤m+2*mass w V then
        originalCrossUnionCoeff w ({u}:Set ℝ) f H J Δ V*mobiusSign Vᶜ else 0)=0
  simp_rw [hpoint]
  rw [← original_cross_mark_eq_signed_union]
  exact two_tiny_original_cross_zero u s t D H J Δ f hs ht hsmall hlong hDH hDJ hΔ hst hH hJ


/-- On the plateau, the empty merged union and the one containing
the first tiny prime have opposite, nonzero weights for a nonzero
kernel. This identifies cancellation of terms, not absent support. -/
theorem plateau_opposite_literal_union_terms (u s t D H J Δ : ℝ) (f : ℝ→ℝ)
    (hs : 0<s) (ht : 0<t) (hsmall : s+t<u) (hlong : u<D)
    (hu : u<1/2) (hΔ : 0<Δ) (hH : Δ+s+t≤H) (hJ : Δ+s+t≤J) :
    let w := rightLabels u s t D
    let V₀ : Finset (Fin 4) := {0}
    let V₁ : Finset (Fin 4) := {0,1}
    originalCrossUnionCoeff w ({u}:Set ℝ) f H J Δ V₀*mobiusSign V₀ᶜ = -f u ∧
      originalCrossUnionCoeff w ({u}:Set ℝ) f H J Δ V₁*mobiusSign V₁ᶜ = f u := by
  classical
  let w := rightLabels u s t D
  have hw (V : Finset (Fin 4)) (h0 : (0:Fin 4)∈V) :
      originalCrossUnionCoeff w ({u}:Set ℝ) f H J Δ V =
        f u * doubleSieveUnionCoeff (layerCoeff w H Δ) (layerCoeff w J Δ) (V\{0}) *
          mobiusSign (V\{0}) := by
    unfold originalCrossUnionCoeff
    rw [sum_eq_single_of_mem ({0}:Finset (Fin 4)) (mem_powerset.2
      (fun i hi=>(mem_singleton.1 hi).symm ▸ h0))]
    · have hm : mass w ({0}:Finset (Fin 4))=u := by simp [w,mass,rightLabels]
      rw [show markWeight w ({u}:Set ℝ) f ({0}:Finset (Fin 4))=f u by
        rw [markWeight,hm,ite_eq_left (by simp),tieWeight,ite_eq_right hu.ne,one_mul]]
    · intro U _ hU
      rw [other_mark_weight_zero hs ht hsmall hlong hU,zero_mul,zero_mul]
  have hempty (K : ℝ) (hK : Δ+s+t≤K) : layerCoeff w K Δ ∅=1 := by
    simp only [layerCoeff,mobiusSign,card_empty,pow_zero,one_mul,mass,sum_empty]
    exact ramp_one K Δ _ hΔ (by linarith)
  have hsingle (K : ℝ) (hK : Δ+s+t≤K) : layerCoeff w K Δ ({1}:Finset (Fin 4))=-1 := by
    simp only [layerCoeff,mobiusSign,card_singleton,pow_one,mass,sum_singleton]
    rw [ramp_one K Δ _ hΔ (by change s+Δ≤K; linarith),mul_one]
  have hd0 : doubleSieveUnionCoeff (layerCoeff w H Δ) (layerCoeff w J Δ)
      (∅ : Finset (Fin 4))=1 := by
    let E : Finset (Fin 4):=∅
    have hz : (E.powerset ×ˢ E.powerset).filter (fun p=>p.1∪p.2=E)={(E,E)} := by dsimp [E]; decide
    unfold doubleSieveUnionCoeff
    change (∑ p∈(E.powerset ×ˢ E.powerset).filter (fun p=>p.1∪p.2=E),
      layerCoeff w H Δ p.1*layerCoeff w J Δ p.2)=1
    rw [hz,sum_singleton,hempty H hH,hempty J hJ,one_mul]
  have hd1 : doubleSieveUnionCoeff (layerCoeff w H Δ) (layerCoeff w J Δ)
      ({1}:Finset (Fin 4))=-1 := by
    let E : Finset (Fin 4) := ∅
    let A : Finset (Fin 4) := {1}
    have hp : (A.powerset ×ˢ A.powerset).filter (fun p=>p.1∪p.2=A) =
        {(E,A),(A,E),(A,A)} := by dsimp [A,E]; decide
    unfold doubleSieveUnionCoeff
    change (∑ p∈(A.powerset ×ˢ A.powerset).filter (fun p=>p.1∪p.2=A),
      layerCoeff w H Δ p.1*layerCoeff w J Δ p.2)=-1
    rw [hp,sum_insert (by dsimp [A,E]; decide),sum_insert (by dsimp [A,E]; decide),sum_singleton]
    simp only [E,A,hempty H hH,hempty J hJ,hsingle H hH,hsingle J hJ]
    norm_num
  have hc₀ : ({0}:Finset (Fin 4))ᶜ={1,2,3} := by decide
  have hc₁ : ({0,1}:Finset (Fin 4))ᶜ={2,3} := by decide
  have hd₀ : ({0}:Finset (Fin 4))\{0}=∅ := by decide
  have hd₁ : ({0,1}:Finset (Fin 4))\{0}={1} := by decide
  change originalCrossUnionCoeff w ({u}:Set ℝ) f H J Δ {0}*mobiusSign ({0}:Finset (Fin 4))ᶜ = -f u ∧
    originalCrossUnionCoeff w ({u}:Set ℝ) f H J Δ {0,1}*mobiusSign ({0,1}:Finset (Fin 4))ᶜ = f u
  constructor
  · rw [hw {0} (by decide),hd₀,hd0,hc₀]
    norm_num [mobiusSign]
  · rw [hw {0,1} (by decide),hd₁,hd1,hc₁]
    norm_num [mobiusSign]

/-- The ordered source heights with 20 layers in this subrectangle.
The largest is the actual H=(1-2u)/5. -/
def sourceLayerWidth (u : ℝ) : ℝ := (1-2*u)/100
def sourceHeight (u : ℝ) (i : Fin 20) : ℝ := ((i.val+1:ℕ):ℝ)*sourceLayerWidth u

/-- Genuine growing degree windows, not a single exact ray: the
original mark is u and the 4 merged degrees remain between .378
and .380. The actual log kernel at u,v may be used for f(u). -/
theorem closed_subrectangle_two_tiny_layer_cancellation
    (u v s t D m : ℝ) (f : ℝ→ℝ)
    (hu : (378/1000:ℝ)≤u) (hu' : u≤3784/10000)
    (_hv : (397/1000:ℝ)≤v) (_hv' : v≤400/1000)
    (hs : (3/10000:ℝ)≤s) (hs' : s≤4/10000)
    (ht : (6/10000:ℝ)≤t) (ht' : t≤7/10000)
    (hD : (6205/10000:ℝ)≤D) (hm : (29/100:ℝ)≤m)
    (i j : Fin 20) :
    let w := rightLabels u s t D
    (∑ V : Finset (Fin 4), if ((378/1000:ℝ)≤mass w V ∧ mass w V≤380/1000) ∧
        1≤m+2*mass w V then originalCrossUnionCoeff w ({u}:Set ℝ) f
          (sourceHeight u i) (sourceHeight u j) (sourceLayerWidth u) V*mobiusSign Vᶜ else 0)=0 := by
  have hΔ : 0<sourceLayerWidth u := by unfold sourceLayerWidth; linarith
  have hst : s+t≤sourceLayerWidth u := by unfold sourceLayerWidth; linarith
  have h₁ (i : Fin 20) : sourceHeight u i=sourceLayerWidth u ∨
      sourceLayerWidth u+s+t≤sourceHeight u i := by
    by_cases h0 : i.val=0
    · left
      simp [sourceHeight,h0]
    · right
      have hn : 2 ≤ i.val + 1 := by omega
      have hi : (2:ℝ)≤((i.val+1:ℕ):ℝ) := by exact_mod_cast hn
      have hmul := mul_le_mul_of_nonneg_right hi hΔ.le
      unfold sourceHeight
      linarith
  have h₂ (i : Fin 20) : sourceHeight u i≤D := by
    have hi : (((i.val+1:ℕ):ℝ))≤(20:ℝ) := by exact_mod_cast i.2
    have hmul := mul_le_mul_of_nonneg_right hi hΔ.le
    unfold sourceHeight sourceLayerWidth at *
    linarith
  exact two_tiny_failed_degree_cells_cancel u s t D (sourceHeight u i) (sourceHeight u j)
    (sourceLayerWidth u) m _ _ f (by linarith) (by linarith) (by linarith) (by linarith)
    (h₂ i) (h₂ j) hΔ hst (h₁ i) (h₁ j) hu (by linarith) (by linarith)


/-- Pair-dependent cutoff and normalization coefficients can be
kept verbatim: all the exact failed-side merged pair sums vanish. -/
theorem closed_subrectangle_weighted_layers_cancel
    (u v s t D m : ℝ) (f : ℝ→ℝ)
    (hu : (378/1000:ℝ)≤u) (hu' : u≤3784/10000)
    (hv : (397/1000:ℝ)≤v) (hv' : v≤400/1000)
    (hs : (3/10000:ℝ)≤s) (hs' : s≤4/10000)
    (ht : (6/10000:ℝ)≤t) (ht' : t≤7/10000)
    (hD : (6205/10000:ℝ)≤D) (hm : (29/100:ℝ)≤m)
    (K : Fin 20→Fin 20→ℝ) :
    let w := rightLabels u s t D
    (∑ i : Fin 20,∑ j : Fin 20,K i j*
      (∑ V : Finset (Fin 4), if ((378/1000:ℝ)≤mass w V ∧ mass w V≤380/1000) ∧
          1≤m+2*mass w V then originalCrossUnionCoeff w ({u}:Set ℝ) f
            (sourceHeight u i) (sourceHeight u j) (sourceLayerWidth u) V*mobiusSign Vᶜ else 0))=0 := by
  simp only [closed_subrectangle_two_tiny_layer_cancellation u v s t D m f
    hu hu' hv hv' hs hs' ht ht' hD hm,mul_zero,sum_const_zero]


end

end OddTwin.Certs.Quadrature.OrderedUnion.Empirical.InteriorTwoTinyCancellation
