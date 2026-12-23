import ClosedPrinted
import ClosedOnto

/- The unrestricted printed moment for the actual smooth monic sample.
   Both top data and residue masks may depend on all three vectors. -/
open OddCarrier OddGoldbach OddGoldbach.Critical OddGoldbach.Windows Polynomial Finset
open OddTwin.Char3SingleRowEngine OddTwin.Char3SingleRowAndReflection
open PaperThree.Syzygy (events Event)
open scoped Classical
noncomputable section
namespace PaperThree.Lattice
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
variable {p : ℕ} [ctx : OddCarrier.Data p]
variable {B u v : Poly} {U V : Fin 𝓹 → Poly} {w z d j e h m t a : ℕ}

theorem box_left (h3 : 𝓹 = 3) (hm : B.Monic)
    (hd : Matched B u v U V) (hp : paired B U V)
    (hu : Balanced B u e) (x : Tri)
    (hx : monicAt (B.natDegree+w) (synthT h3 U x)) :
    ∃! y : TripleBox 𝓚 (length w e), tripleVal y = x := by
  have hl (i) : B.natDegree+w < (U i).natDegree + 𝓹*length w e := by
    have hu' := hu _ (hd.left.congr i) (hd.left.monic i).ne_zero
    rw [h3]
    unfold length
    omega
  have hw (i : Fin 3) : (x i).degree < length w e := by
    obtain ⟨a,rfl⟩ := (finCongr h3).surjective i
    exact left_window hm hd hp (x:=fromTri h3 x) hx hl a
  refine ⟨fun i => ⟨x i,mem_degreeLT.mpr (hw i)⟩,rfl,?_⟩
  intro y hy
  exact funext fun i => Subtype.ext (congrFun hy i)

theorem box_right (h3 : 𝓹 = 3) (hm : B.Monic)
    (hd : Matched B u v U V) (hp : paired B U V)
    (hv : Balanced B v e) (x : Tri)
    (hx : monicAt (B.natDegree+z) (synthT h3 V x)) :
    ∃! y : TripleBox 𝓚 (length z e), tripleVal y = x := by
  have hl (i) : B.natDegree+z < (V i).natDegree + 3*length z e := by
    have hv' := hv _ (hd.rightJet i) (hd.rightMonic i).ne_zero
    unfold length
    omega
  have hw := (right_coordinates hm hd hp hx hl).1
  refine ⟨fun i => ⟨x i,mem_degreeLT.mpr (mem_vectors.mp (mem_triBox.mp hw i))⟩,rfl,?_⟩
  intro y hy
  exact funext fun i => Subtype.ext (congrFun hy i)

theorem kernel (h3 : 𝓹 = 3) (hm : B.Monic) (hp : paired B U V) (x y : Tri) :
    cartier (polar B*(synthT h3 U x * synthT h3 V y)) = 0 ↔ dot3 x y = 0 := by
  have he := hp.zero_iff hm.ne_zero (fromTri h3 x) (fromTri h3 y)
  change _ ↔ ∑ i, x (finCongr h3 i) * y (finCongr h3 i) = 0 at he
  rw [(finCongr h3).sum_comp (fun i => x i * y i),Fin.sum_univ_three] at he
  exact he

def deviation (B : Poly) (m t h : ℕ) (Y : Poly) := rightUnit B m t h Y - 1

theorem formula (B : Poly) (m t h : ℕ) (Y : Poly) :
    deviation B m t h Y =
    (if IsCoprime Y B then rightWeight m t h Y else 0) - 1 := by
  unfold deviation rightUnit ifUnit
  exact congrArg (· - (1:ℝ)) (if_congr isCoprime_comm rfl rfl)

theorem support (hh : Fit m t h) {Y : Poly} (hy : rightUnit B m t h Y ≠ 0) :
    monicAt h Y ∧ smoothAt (cap m t) Y ∧ IsCoprime Y B := by
  obtain ⟨hm,hc⟩ := right_unit_mem hy
  obtain ⟨ha,hb⟩ := sample_property hh residual_monics hm
  exact ⟨ha,hb,hc.symm⟩

theorem deviation_bound (hh : Fit m t h) (hm : price m * m ≤ j) (Y : Poly) :
    |deviation B m t h Y| ≤ (𝓺:ℝ)^j := by
  have hc : price m ^ m ≤ 𝓺^j := by
    have h1 : price m ≤ 𝓺^(price m) :=
      (show price m < 2^(price m) from Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left order_gt_one _)
    exact (Nat.pow_le_pow_left h1 m).trans (by rw [←pow_mul];exact Nat.pow_le_pow_right order_pos hm)
  have hc' : (price m:ℝ)^m ≤ (𝓺:ℝ)^j := by exact_mod_cast hc
  have hp := one_le_pow₀ (n:=j) order_gt_one_real.le
  have ha := right_unit_bounds (B:=B) hh Y
  rw [deviation,abs_le]
  constructor <;> linarith [ha.1,ha.2]

theorem printed_slots (h3 : 𝓹 = 3) (hz : z = d/3+j) (hw : w+z=d)
    (ha : 3*a ≤ d) (he : e ≤ j) (hj : 0 < j) (hlo : 30*j ≤ d) (hhi : d ≤ j^2)
    (V : Fin 𝓹 → Poly) (hh : Fit m t (B.natDegree+z)) (hm : price m * m ≤ j)
    (accept : Event 𝓚 (length w e) (length z e) → Prop) :
    let Δ := fun y : TripleBox 𝓚 (length z e) =>
      deviation B m t (B.natDegree+z) (synthT h3 V (tripleVal y))
    |∑ x ∈ (events 𝓚 (length w e) (length z e)).filter accept,
        Δ x.2.1 * Δ x.2.2| / (𝓺:ℝ)^(w+2*z-a) ≤ ((𝓺:ℝ)^(2*j))⁻¹ := by
  intro Δ
  refine printed_general hz hw ha he hj hlo hhi order_ge _ (filter_subset _ _)
    (fun x => Δ x.2.1 * Δ x.2.2) ?_
  intro x _
  rw [abs_mul,sq]
  exact mul_le_mul (deviation_bound hh hm _) (deviation_bound hh hm _)
    (abs_nonneg _) (by positivity)

#print axioms box_left
#print axioms box_right
#print axioms kernel
#print axioms formula
#print axioms support
#print axioms deviation_bound
#print axioms printed_slots
end PaperThree.Lattice
end
