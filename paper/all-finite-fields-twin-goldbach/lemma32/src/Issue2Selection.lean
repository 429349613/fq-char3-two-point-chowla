import ClosedAsymptotic

/- Normalize the first moment at the scale of the selected left factors.
   The product target K stays fixed when the internal jet parameter u varies. -/
open Filter OddCarrier OddGoldbach OddGoldbach.Critical OddGoldbach.Windows
open OddGoldbach.Cost Polynomial Finset
open scoped Classical
noncomputable section
namespace PaperThree.Lattice
set_option maxHeartbeats 3200000
set_option maxRecDepth 13000

theorem square_le_binary {r : ℕ} (hr : 4 ≤ r) : r^2 ≤ 2^r := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ 2 n]
    nlinarith [Nat.mul_le_mul_right n hn]

theorem absorb_left_size {α : ℝ} (ha : 0 < α) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, α*n ≤ 480*(r:ℝ) → n ≤ 2^r := by
  filter_upwards [eventually_linear 1920 ha, eventually_linear (480*480/α) ha]
    with n hn hn' r h
  have hr : 4 ≤ (r:ℝ) := by linarith
  have hsize : 480 ≤ α*r := by
    have H := (div_le_iff₀ ha).mp (hn'.trans h)
    linarith
  have hsq : (n:ℝ) ≤ (r:ℝ)^2 := by
    apply (mul_le_mul_iff_right₀ ha).mp
    nlinarith only [h,mul_le_mul_of_nonneg_right hsize (Nat.cast_nonneg (α:=ℝ) r)]
  exact Nat.le_trans (show n ≤ r^2 by exact_mod_cast hsq) (square_le_binary (by exact_mod_cast hr))

variable {p : ℕ} [ctx : OddCarrier.Data p] {c C θ : ℝ}

theorem fixed_product_selection (h3 : 𝓹 = 3) (hc : 0 < c) (hC : 0 < C)
    (hθ : 0 < θ) :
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
      (∃ D ∈ vectors B.natDegree, dual B 0 D) ∧
      ∀ D : Poly, dual B 0 D → ∀ K : Poly, ∀ S : Poly → Finset Poly,
        (∀ u ∈ regular B D r, ∀ f ∈ S u,
          f ∈ monicJet B u w ∧ f ∈ leftPool B m l (B.natDegree+w)) →
        (∑ u ∈ regular B D r, ∑ f ∈ S u, Loss B (D-u) M K z h m t f ^ 2) /
          (𝓺:ℝ)^(B.natDegree+2*z) ≤ ((𝓺:ℝ)^(j+16*r))⁻¹ ∧
        (∑ u ∈ regular B D r, ∑ f ∈ S u, |Loss B (D-u) M K z h m t f|) *
          ((n:ℝ) * (𝓺:ℝ)^(6*r)) ≤ (𝓺:ℝ)^(B.natDegree+w+freeLen w z h M.natDegree) := by
  obtain ⟨m,H⟩ := selected_conclusion h3 hc hC hθ
  refine ⟨m,?_⟩
  intro κ hκ
  obtain ⟨a,ha,H'⟩ := H κ hκ
  refine ⟨a,ha,?_⟩
  intro α hα hα' digit
  filter_upwards [H' α hα hα' digit,absorb_left_size hα] with n hn hn'
    B M d j h hd hBD hj hj' hh hb hs hm hrough z w r t l
  obtain ⟨hw,hr,hl,ht,sel⟩ := hn B M d j h hd hBD hj hj' hh hb hs hm hrough
  obtain ⟨_,_,_,_,left,_,center,integrated⟩ := sel
  refine ⟨hw,hr,hl,ht,center,?_⟩
  intro D hD K S hS
  have fam : Family B D w r S := by
    intro u hu
    obtain ⟨U,V,hUV,hpair⟩ := dual_bases hb hs (hD.partner u)
    refine ⟨U,V,hUV,hpair,?_⟩
    intro f hf
    obtain ⟨hjet,hmemb⟩ := hS u hu f hf
    exact ⟨hjet,squarefree_primitive _ _ (left f hmemb).2.2.1⟩
  obtain ⟨L2,L1⟩ := (integrated D hD).2 (fun _ => K) S fam
  refine ⟨L2,le_trans ?_ L1⟩
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
  have hnq : n ≤ 𝓺^r := (hn' r hr).trans (Nat.pow_le_pow_left order_gt_one r)
  rw [show 7*r=r+6*r by omega,pow_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hnq) (by positivity)

#print axioms square_le_binary
#print axioms absorb_left_size
#print axioms fixed_product_selection
end PaperThree.Lattice
end
