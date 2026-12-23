import ClosedGood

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

theorem split_at (h3 : 𝓹 = 3) (hr : 5 ≤ r) (hr' : r=j/240)
    (hj : 1500*j ≤ d) (hz : z=d/3+j) (hw : w+z=d)
    (hh : h+3*M.natDegree ≤ r) : Split w z h M.natDegree r := by
  constructor <;> first | omega | (rw [h3];omega)

theorem degree_level (h3 : 𝓹 = 3) (hm : 0 < m)
    (hb : B.Monic) (hs : Squarefree B) (hM : M.Monic) (hrough : rough y B)
    (hy : 5000*r ≤ y) (hr : 5 ≤ r) (hr' : r=j/240)
    (hj : 1500*(blockSize m+1)*j ≤ d) (hsz : blockSize m ^ 2 ≤ j)
    (hz : z=d/3+j) (hw : w+z=d) (hh : h+3*M.natDegree ≤ r)
    (hcap : 40*(B.natDegree+z) ≤ m*z)
    {L : ℕ} (hq : Bill m (2*B.natDegree+d) L r) :
    Level B M w z h m ((B.natDegree+w)/blockSize m) ((B.natDegree+z)/blockSize m) r y L := by
  have hl : 1500*j ≤ d := (Nat.mul_le_mul_right _ (show 1500 ≤ 1500*(blockSize m+1) by omega)).trans hj
  have H := split_at h3 hr hr' hl hz hw hh
  have h₀ := (H.order (b:=0)).2.1
  have ht₀ : 4800*r*blockSize m ≤ B.natDegree+z := by
    have h₁ : 240*r ≤ j := by omega
    have h₂ := (Nat.mul_le_mul_left (1500*(blockSize m+1)) h₁).trans hj
    rw [show 1500*(blockSize m+1)*(240*r)=360000*(r*blockSize m)+360000*r by ring] at h₂
    rw [mul_assoc]
    omega
  have ht := (Nat.le_div_iff_mul_le (Cost.block_pos m)).mpr ht₀
  have ht' := ht.trans (Nat.div_le_div_right (Nat.add_le_add_left h₀ B.natDegree))
  have hl' := fit m (B.natDegree+w) (by omega)
  have hr₀ := fit m (B.natDegree+z) (by omega)
  refine build_level hb hs hM hrough hy (by omega) H hl' hr₀ (by omega)
    (by rw [h3];omega) ((Nat.div_le_self _ _).trans (by omega))
    ((Nat.div_le_self _ _).trans (by omega)) ?_ hq
  let t := (B.natDegree+z)/blockSize m
  change cap m t ≤ z/20
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 20)).mpr
  apply Nat.le_of_mul_le_mul_left _ hm
  have hc : m*cap m t ≤ 2*(B.natDegree+z) :=
    (cap_mul _ _).trans (Nat.mul_le_mul_left 2 hr₀.floor)
  rw [←mul_assoc]
  omega

#print axioms split_at
#print axioms degree_level
end PaperThree.Lattice
end
