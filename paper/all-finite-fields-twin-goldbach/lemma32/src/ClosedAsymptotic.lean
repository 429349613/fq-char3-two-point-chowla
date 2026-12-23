import ClosedSelected
import ClosedSchedule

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

variable {c C κ θ α : ℝ}

/-- All bounded bottom and top data, with the smoothness chosen before
    the roughness and the integer degree threshold allowed to depend on
    both. The balance parameter may be any integer up to 24 floor(j/240). -/
def SelectedConclusion (h3 : 𝓹 = 3) (c C θ : ℝ) : Prop :=
  ∃ m : ℕ, ∀ κ : ℝ, 0 < κ → ∃ α₀ : ℝ, 0 < α₀ ∧
    ∀ α : ℝ, 0 < α → α ≤ α₀ → ∀ digit : ℕ,
    ∀ᶠ n : ℕ in atTop, ∀ B M : Poly, ∀ d j h : ℕ,
      c*n ≤ d → ((B.natDegree+d:ℕ):ℝ) ≤ C*n →
      α*n ≤ j → (j:ℝ) ≤ 2*α*n → h+3*M.natDegree ≤ digit →
      B.Monic → Squarefree B → M.Monic → rough ⌊κ*n⌋₊ B →
      let z := d/3+j
      let w := d-z
      let r := j/240
      let t := (B.natDegree+z)/blockSize m
      let l := (B.natDegree+w)/blockSize m
      w+z=d ∧ α*n ≤ 480*(r:ℝ) ∧
      (cap m l:ℝ) ≤ θ*n ∧ (cap m t:ℝ) ≤ θ*n ∧
      Selection h3 B M w z j h m l t r

theorem selected_conclusion (h3 : 𝓹 = 3) (hc : 0 < c) (hC : 0 < C)
    (hθ : 0 < θ) : SelectedConclusion h3 c C θ := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max (2*C/θ) (120*C/c))
  have hm' : 0 < (m:ℝ) := lt_trans (by positivity) hm
  have ht := (div_lt_iff₀ hθ).mp (lt_of_le_of_lt (le_max_left _ _) hm)
  have hu := (div_lt_iff₀ hc).mp (lt_of_le_of_lt (le_max_right _ _) hm)
  refine ⟨m,?_⟩
  intro κ hκ
  let R := 3000*((blockSize m:ℝ)+1)
  have hR : 0 < R := by unfold R;positivity
  refine ⟨min (κ/50) (c/R),by positivity,?_⟩
  intro α hα hα' digit
  have hκ' : 50*α ≤ κ := by linarith only [hα'.trans (min_le_left _ _)]
  have hs : R*α ≤ c := by rw [mul_comm];exact (le_div_iff₀ hR).mp (hα'.trans (min_le_right _ _))
  obtain ⟨L,hL⟩ := level_schedule h3 hC hα (show 0 < m by exact_mod_cast hm') ht.le hu.le hκ' hs
  filter_upwards [hL,eventually_linear ((240*digit:ℕ):ℝ) hα,
    eventually_linear ((price m*m:ℕ):ℝ) hα,eventually_linear C (show 0 < α^2 by positivity)]
    with n hn h₀ h₁ h₂ B M d j h hd hd' hj hj' hh hb hsq hM hr z w r t l
  have hlim : 240*digit ≤ j := by exact_mod_cast h₀.trans hj
  obtain ⟨A,hcap,hrj⟩ := hn B M d j h hd hd' hj hj' (by omega) hb hsq hM hr
  change Level B M w z h m l t r ⌊κ*n⌋₊ L at A
  have hpos := A.split.pos
  have hd₀ := A.split.deep
  have hln : 30*j ≤ d := by unfold r z at hd₀;unfold r at hpos;omega
  have hw : w+z=d := by unfold w z;omega
  have hjd : d ≤ j^2 := by
    have hjd' : (d:ℝ) ≤ (j:ℝ)^2 := by
      have ha := pow_le_pow_left₀ (mul_nonneg hα.le (Nat.cast_nonneg n)) hj 2
      rw [mul_pow] at ha
      push_cast at hd'
      linarith only [ha,hd',mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α:=ℝ) n),
        Nat.cast_nonneg (α:=ℝ) B.natDegree]
    exact_mod_cast hjd'
  refine ⟨hw,hrj,?_,hcap,selection_at h3 A (by rw [hw])
    (by omega) (by omega) (by exact_mod_cast h₁.trans hj)⟩
  have hcap' : (m:ℝ)*cap m l ≤ 2*((B.natDegree+d:ℕ):ℝ) := by
    exact_mod_cast (cap_mul m l).trans (Nat.mul_le_mul_left 2
      (A.left.floor.trans (show B.natDegree+w ≤ B.natDegree+d by omega)))
  apply le_of_mul_le_mul_left _ hm'
  linarith only [hcap',hd',mul_le_mul_of_nonneg_right ht.le (Nat.cast_nonneg (α:=ℝ) n)]

theorem lemma32_on_selection (F : Type) [Field F] [Fintype F] {a : ℕ}
    (hq : Fintype.card F = 3^a) (hc : 0 < c) (hC : 0 < C) (hθ : 0 < θ) :
    let : CharP F 3 := charP_of_card_eq_prime_pow hq
    let : OddCarrier.Data 3 := DswLeastPrime.mkOddData3 F 3 (by decide)
    SelectedConclusion (ringChar.eq F 3) c C θ := by
  let : CharP F 3 := charP_of_card_eq_prime_pow hq
  let : OddCarrier.Data 3 := DswLeastPrime.mkOddData3 F 3 (by decide)
  exact selected_conclusion (ringChar.eq F 3) hc hC hθ

#print axioms selected_conclusion
#print axioms lemma32_on_selection
end PaperThree.Lattice
end
