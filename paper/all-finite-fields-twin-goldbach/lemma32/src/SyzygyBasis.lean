import OddTwin.Core.Char3SingleRowEngine

/-! An elementary reduced syzygy basis. Divide in the coordinate in which
the shorter generator realizes its height. No asymptotic or primitivity
hypothesis is needed for this reduction. -/
open scoped Classical Polynomial
open Polynomial OddTwin OddTwin.Char3SingleRowAndReflection OddTwin.Char3SingleRowEngine
noncomputable section
namespace PaperThree.Syzygy
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {F : Type*} [Field F]
abbrev Vec (F : Type*) [Field F] := Fin 3 → F[X]

theorem cross_exists (x : Vec F) : ∃ u v : Vec F, cross3 u v = x := by
  let g := EuclideanDomain.gcd (x 0) (x 1)
  by_cases hg : g = 0
  · obtain ⟨h0,h1⟩ := EuclideanDomain.gcd_eq_zero_iff.mp hg
    refine ⟨![1,0,0],![0,x 2,0],?_⟩
    funext i
    fin_cases i <;> simp [cross3,h0,h1]
  obtain ⟨a,ha⟩ := EuclideanDomain.gcd_dvd_left (x 0) (x 1)
  obtain ⟨b,hb⟩ := EuclideanDomain.gcd_dvd_right (x 0) (x 1)
  change x 0 = g * a at ha
  change x 1 = g * b at hb
  let A := EuclideanDomain.gcdA (x 0) (x 1)
  let B := EuclideanDomain.gcdB (x 0) (x 1)
  have h : a*A+b*B = 1 := by
    have e : g = x 0*A+x 1*B := EuclideanDomain.gcd_eq_gcd_ab _ _
    rw [ha,hb] at e
    apply mul_left_cancel₀ hg
    rw [mul_one]
    linear_combination -e
  refine ⟨![b,-a,0],![x 2*A,x 2*B,-g],?_⟩
  funext i
  fin_cases i <;> simp [cross3,ha,hb]
  · ring
  · ring
  · linear_combination x 2*h

theorem minor_le (u v : Vec F) (i j : Fin 3) :
    (u i * v j - u j * v i).natDegree ≤ tripleMaxDeg (cross3 u v) := by
  have refl (a : F[X]) : (a-a).natDegree ≤ tripleMaxDeg (cross3 u v) := by simp
  have rev (a b : F[X]) (h : (a-b).natDegree ≤ tripleMaxDeg (cross3 u v)) :
      (b-a).natDegree ≤ tripleMaxDeg (cross3 u v) := by rw [←neg_sub,natDegree_neg]; exact h
  fin_cases i <;> fin_cases j
  · exact refl _
  · exact le_tripleMaxDeg (cross3 u v) 2
  · exact rev _ _ (le_tripleMaxDeg (cross3 u v) 1)
  · exact rev _ _ (le_tripleMaxDeg (cross3 u v) 2)
  · exact refl _
  · exact le_tripleMaxDeg (cross3 u v) 0
  · exact le_tripleMaxDeg (cross3 u v) 1
  · exact rev _ _ (le_tripleMaxDeg (cross3 u v) 0)
  · exact refl _

theorem shorten {u v : Vec F} (hu : u ≠ 0) (hle : tripleMaxDeg u ≤ tripleMaxDeg v)
    (h : tripleMaxDeg (cross3 u v) < tripleMaxDeg u + tripleMaxDeg v) :
    ∃ w : Vec F, cross3 u w = cross3 u v ∧ tripleMaxDeg w < tripleMaxDeg v := by
  obtain ⟨i,hi,hi'⟩ := exists_coord_eq_tripleMaxDeg hu
  let w : Vec F := fun j => v j - u j*(v i / u i)
  have hw : cross3 u w = cross3 u v := by
    funext j
    fin_cases j <;> simp [cross3,w] <;> ring
  have hwi : (w i).degree < (u i).degree := by
    change (v i - u i*(v i / u i)).degree < _
    rw [←EuclideanDomain.mod_eq_sub_mul_div]
    exact degree_mod_lt _ hi
  have hsmall (j : Fin 3) : (u j * w i).natDegree < tripleMaxDeg u + tripleMaxDeg v := by
    by_cases he : w i = 0
    · rw [he,mul_zero,natDegree_zero]; omega
    rw [degree_eq_natDegree he,degree_eq_natDegree hi] at hwi
    have e : (w i).natDegree < (u i).natDegree := by exact_mod_cast hwi
    exact natDegree_mul_le.trans_lt (add_lt_add_of_le_of_lt (le_tripleMaxDeg u j) (by omega))
  have hlt (j : Fin 3) : (w j).natDegree < tripleMaxDeg v := by
    by_cases hj : w j = 0
    · rw [hj,natDegree_zero];omega
    have hm := minor_le u w i j
    rw [hw] at hm
    have hh := (natDegree_add_le (u i * w j - u j * w i) (u j * w i)).trans_lt
      (max_lt (hm.trans_lt h) (hsmall j))
    rw [sub_add_cancel,natDegree_mul hi hj,hi'] at hh
    omega
  exact ⟨w,hw,max_lt (hlt 0) (max_lt (hlt 1) (hlt 2))⟩

theorem ordered (u v : Vec F) : ∃ a b : Vec F,
    cross3 a b = cross3 u v ∧ tripleMaxDeg a ≤ tripleMaxDeg b ∧
    tripleMaxDeg a + tripleMaxDeg b = tripleMaxDeg u + tripleMaxDeg v := by
  rcases le_total (tripleMaxDeg u) (tripleMaxDeg v) with h|h
  · exact ⟨u,v,rfl,h,rfl⟩
  have he : tripleMaxDeg (-v) = tripleMaxDeg v := by simp [tripleMaxDeg]
  refine ⟨-v,u,?_,he.le.trans h,by rw [he,add_comm]⟩
  funext i
  fin_cases i <;> simp [cross3] <;> ring

structure Reduced (x u v : Vec F) : Prop where
  cross : cross3 u v = x
  sorted : tripleMaxDeg u ≤ tripleMaxDeg v
  height : tripleMaxDeg x = tripleMaxDeg u + tripleMaxDeg v

theorem reduced_exists {x : Vec F} (hx : x ≠ 0) : ∃ u v, Reduced x u v := by
  let P := fun n : ℕ => ∃ a b : Vec F, cross3 a b = x ∧
    tripleMaxDeg a ≤ tripleMaxDeg b ∧ tripleMaxDeg a + tripleMaxDeg b = n
  have hex : ∃ n, P n := by
    obtain ⟨u,v,h⟩ := cross_exists x
    obtain ⟨a,b,he,hs,_⟩ := ordered u v
    exact ⟨_,a,b,he.trans h,hs,rfl⟩
  obtain ⟨u,v,he,hs,ht⟩ := Nat.find_spec hex
  refine ⟨u,v,he,hs,le_antisymm ?_ ?_⟩
  · rw [←he]
    exact tripleMaxDeg_le_iff.mpr (cross3_natDegree_le (le_tripleMaxDeg u) (le_tripleMaxDeg v))
  by_contra! h
  have hu : u ≠ 0 := by
    intro e
    apply hx
    rw [←he,e]
    funext i
    fin_cases i <;> simp [cross3]
  obtain ⟨w,hw,hlt⟩ := shorten hu hs (he.symm ▸ h)
  obtain ⟨a,b,hab,hs',ht'⟩ := ordered u w
  have hk : P (tripleMaxDeg u + tripleMaxDeg w) :=
    ⟨a,b,hab.trans (hw.trans he),hs',ht'⟩
  have := Nat.find_min' hex hk
  omega

end PaperThree.Syzygy
end
#print axioms PaperThree.Syzygy.reduced_exists
