import ClosedLevel

open Filter
open OddCarrier OddGoldbach OddGoldbach.Critical OddGoldbach.Windows
open OddGoldbach.Cost Polynomial Finset
open scoped Classical
noncomputable section
namespace PaperThree.Lattice
set_option maxHeartbeats 3100000
set_option maxRecDepth 13000
variable {p : ℕ} [ctx : OddCarrier.Data p]
variable {B u v M K : Poly} {U V : Fin 𝓹 → Poly} {w z j h m l t r y d : ℕ}

variable {c C α κ θ : ℝ}

theorem level_schedule (h3 : 𝓹 = 3) (_hC : 0 < C) (hα : 0 < α)
    (hm : 0 < m) (hθ : 2*C ≤ m*θ) (hc : 120*C ≤ m*c)
    (hκ : 50*α ≤ κ) (hsize : 3000*((blockSize m:ℝ)+1)*α ≤ c) :
    ∃ L : ℕ, ∀ᶠ n : ℕ in atTop, ∀ B M : Poly, ∀ d j h : ℕ,
      c*n ≤ d → ((B.natDegree+d:ℕ):ℝ) ≤ C*n →
      α*n ≤ j → (j:ℝ) ≤ 2*α*n → h+3*M.natDegree ≤ j/240 →
      B.Monic → Squarefree B → M.Monic → rough ⌊κ*n⌋₊ B →
      let z := d/3+j
      let w := d-z
      let r := j/240
      let t := (B.natDegree+z)/blockSize m
      let l := (B.natDegree+w)/blockSize m
      Level B M w z h m l t r ⌊κ*n⌋₊ L ∧ (cap m t:ℝ) ≤ θ*n ∧ α*n ≤ 480*(r:ℝ) := by
  obtain ⟨A,hA⟩ := exists_nat_gt (960*C/α)
  have hA' := (div_lt_iff₀ hα).mp hA
  obtain ⟨r₀,hr₀⟩ := eventually_atTop.1 (bill_uniform m A)
  refine ⟨4*A,?_⟩
  filter_upwards [eventually_linear ((blockSize m ^ 2:ℕ):ℝ) hα,
    eventually_linear ((240*(r₀+5):ℕ):ℝ) hα]
    with n hb0 hr1 B M d j h hd hd' hj hj' hh hb hs hM hrough z w r t l
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hr : 240*(r₀+5) ≤ j := by exact_mod_cast hr1.trans hj
  have hblock : blockSize m ^ 2 ≤ j := by exact_mod_cast hb0.trans hj
  have hrj : j ≤ 480*r := by unfold r;omega
  have hrj' : α*n ≤ 480*(r:ℝ) := hj.trans (by exact_mod_cast hrj)
  have hjd : 1500*(blockSize m+1)*j ≤ d := by
    have hbd := mul_le_mul_of_nonneg_right hsize hn
    have hjd : 1500*((blockSize m:ℝ)+1)*j ≤ d := by
      linarith only [hbd,hd,mul_le_mul_of_nonneg_left hj' (show 0 ≤ (blockSize m:ℝ)+1 by positivity)]
    exact_mod_cast hjd
  have hl : 1500*j ≤ d :=
    (Nat.mul_le_mul_right _ (show 1500 ≤ 1500*(blockSize m+1) by omega)).trans hjd
  have hw : w+z=d := by unfold w z;omega
  have hdz : d ≤ 3*z := by unfold z;omega
  have hq : 2*B.natDegree+d ≤ A*r := by
    have hbn : 2*(B.natDegree:ℝ)+d ≤ (A:ℝ)*r := by
      push_cast at hd'
      linarith only [hd',Nat.cast_nonneg (α:=ℝ) d,mul_le_mul_of_nonneg_right hA'.le hn,
        mul_le_mul_of_nonneg_left hrj' (Nat.cast_nonneg (α:=ℝ) A)]
    exact_mod_cast hbn
  have hcap : 40*(B.natDegree+z) ≤ m*z := by
    have hdz' : (d:ℝ) ≤ 3*(z:ℝ) := by exact_mod_cast hdz
    have hzd : (z:ℝ) ≤ d := by exact_mod_cast (show z ≤ d by omega)
    have hc' : 40*((B.natDegree:ℝ)+z) ≤ (m:ℝ)*z := by
      push_cast at hd'
      linarith only [hd',hzd,mul_le_mul_of_nonneg_right hc hn,
        mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) m),
        mul_le_mul_of_nonneg_left hdz' (Nat.cast_nonneg (α:=ℝ) m)]
    exact_mod_cast hc'
  have hy : 5000*r ≤ ⌊κ*n⌋₊ := by
    apply Nat.le_floor
    push_cast
    have h₀ : 240*(r:ℝ) ≤ j := by exact_mod_cast (show 240*r ≤ j by unfold r;omega)
    linarith only [h₀,hj',mul_le_mul_of_nonneg_right hκ hn,Nat.cast_nonneg (α:=ℝ) r]
  have H := degree_level h3 hm hb hs hM hrough hy (show 5 ≤ r by unfold r;omega)
    rfl hjd hblock (show z=d/3+j from rfl) hw hh hcap
    (hr₀ r (by unfold r;omega) (2*B.natDegree+d) hq)
  refine ⟨H,?_,hrj'⟩
  have hcap' : (m:ℝ)*cap m t ≤ 2*((B.natDegree+d:ℕ):ℝ) := by
    exact_mod_cast (cap_mul m t).trans (Nat.mul_le_mul_left 2
      (H.right.floor.trans (show B.natDegree+z ≤ B.natDegree+d by omega)))
  apply le_of_mul_le_mul_left _ (show 0 < (m:ℝ) by positivity)
  linarith only [hcap',hd',mul_le_mul_of_nonneg_right hθ hn]

#print axioms level_schedule
end PaperThree.Lattice
end
