import SyzygyBasis

/-! Exact dimension and counting in a truncated syzygy module. -/
open scoped Classical Polynomial
open Polynomial OddTwin OddTwin.Char3SingleRowAndReflection OddTwin.Char3SingleRowEngine
noncomputable section
namespace PaperThree.Syzygy
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000
variable {F : Type*} [Field F]
variable {x u v y c : Vec F} {m k d : ℕ}

theorem dot_comm (u v : Vec F) : dot3 u v = dot3 v u := by
  unfold dot3; ring

theorem Reduced.left (h : Reduced x u v) : dot3 x u = 0 := by
  rw [dot_comm,←h.cross,dot3_cross3_left]

theorem Reduced.right (h : Reduced x u v) : dot3 x v = 0 := by
  rw [dot_comm,←h.cross,dot3_cross3_right]

theorem Reduced.primitive (h : Reduced x u v) (hc : dot3 c x = 1) :
    IsPrimitiveTriple u ∧ IsPrimitiveTriple v := by
  rw [← h.cross] at hc
  constructor
  · refine ⟨cross3 v c,?_⟩
    simp [dot3,cross3] at hc ⊢
    linear_combination hc
  · refine ⟨cross3 c u,?_⟩
    simp [dot3,cross3] at hc ⊢
    linear_combination hc

def combine (u v : Vec F) (a b : F[X]) : Vec F := fun i => a*u i+b*v i

theorem Reduced.dot_combine (h : Reduced x u v) (a b : F[X]) :
    dot3 x (combine u v a b) = 0 := by
  have h₁ := h.left
  have h₂ := h.right
  unfold dot3 at *
  unfold combine
  linear_combination a*h₁+b*h₂

theorem Reduced.cramer (h : Reduced x u v) (hc : dot3 c x = 1) (hy : dot3 x y = 0) :
    combine u v (dot3 c (cross3 y v)) (dot3 c (cross3 u y)) = y := by
  rw [← h.cross] at hc hy
  funext i
  have h' : dot3 c (cross3 u v) * y i =
      combine u v (dot3 c (cross3 y v)) (dot3 c (cross3 u y)) i + dot3 (cross3 u v) y * c i := by
    fin_cases i <;> simp [dot3,cross3,combine] <;> ring
  rw [hc,hy,one_mul,zero_mul,add_zero] at h'
  exact h'.symm

theorem Reduced.recover (h : Reduced x u v) (hc : dot3 c x = 1) (a b : F[X]) :
    dot3 c (cross3 (combine u v a b) v) = a ∧
    dot3 c (cross3 u (combine u v a b)) = b := by
  rw [← h.cross] at hc
  simp [dot3,cross3,combine] at hc ⊢
  constructor
  · linear_combination a*hc
  · linear_combination b*hc

theorem box_lt {a : F[X]} (ha : a ∈ V F k) (hz : a ≠ 0) : a.natDegree < k := by
  have H := mem_degreeLT.mp ha
  rw [degree_eq_natDegree hz] at H
  exact_mod_cast H

theorem box_of_lt {a : F[X]} (ha : a.natDegree < k) : a ∈ V F k :=
  mem_degreeLT.mpr (degree_le_natDegree.trans_lt (by exact_mod_cast ha))

theorem mul_in_box {a b : F[X]} (ha : a ∈ V F k) (hb : b.natDegree ≤ d) :
    a * b ∈ V F (k+d) := by
  by_cases h : a = 0
  · rw [h,zero_mul]; exact (V F _).zero_mem
  exact box_of_lt (natDegree_mul_le.trans_lt (add_lt_add_of_lt_of_le (box_lt ha h) hb))

theorem mul_trunc {a b : F[X]} (ha : a ∈ V F (k-d)) (hb : b.natDegree ≤ d) :
    a * b ∈ V F k := by
  by_cases h : a = 0
  · rw [h,zero_mul]; exact (V F _).zero_mem
  have := box_lt ha h
  exact box_of_lt (natDegree_mul_le.trans_lt (by omega))

theorem cross_trunc (hy : ∀ i, y i ∈ V F k) (v : Vec F) (i : Fin 3) :
    cross3 y v i ∈ V F (k+tripleMaxDeg v) := by
  have hem (j l : Fin 3) : y j * v l - y l * v j ∈ V F (k+tripleMaxDeg v) :=
    (V F _).sub_mem (mul_in_box (hy j) (le_tripleMaxDeg v l))
      (mul_in_box (hy l) (le_tripleMaxDeg v j))
  fin_cases i
  · exact hem 1 2
  · exact hem 2 0
  · exact hem 0 1

theorem scale_trunc {a : F[X]} (hx : x ≠ 0) (h : ∀ i, a * x i ∈ V F (k+m))
    (he : tripleMaxDeg x = d+m) : a ∈ V F (k-d) := by
  by_cases ha : a = 0
  · rw [ha]; exact (V F _).zero_mem
  obtain ⟨i,hi,hi'⟩ := exists_coord_eq_tripleMaxDeg hx
  have hh := box_lt (h i) (mul_ne_zero ha hi)
  rw [natDegree_mul ha hi,hi',he] at hh
  exact box_of_lt (by omega)

theorem Reduced.short (h : Reduced x u v) (hc : dot3 c x = 1)
    (hy : dot3 x y = 0) (ht : ∀ i, y i ∈ V F k) :
    dot3 c (cross3 y v) ∈ V F (k-tripleMaxDeg u) ∧
    dot3 c (cross3 u y) ∈ V F (k-tripleMaxDeg v) := by
  have hx := primitive_ne_zero (show IsPrimitiveTriple x from ⟨c,hc⟩)
  constructor
  · apply scale_trunc hx _ h.height
    intro i
    have h' := cross_trunc ht v i
    rw [primitive_triple_syzygy_cross_eq_smul hc hy h.right] at h'
    exact h'
  · apply scale_trunc hx _ (h.height.trans (Nat.add_comm _ _))
    intro i
    have h' := cross_trunc ht u i
    rw [cross3_anticomm, primitive_triple_syzygy_cross_eq_smul hc h.left hy] at h'
    exact (V F _).neg_mem_iff.mp h'

abbrev Fiber (x : Vec F) (k : ℕ) := {y : TripleBox F k // dot3 x (tripleVal y) = 0}

def Reduced.param (h : Reduced x u v) (hx : IsPrimitiveTriple x) (k : ℕ) :
    (V F (k-tripleMaxDeg u) × V F (k-tripleMaxDeg v)) ≃ Fiber x k := by
    let c := Classical.choose hx
    have hc : dot3 c x = 1 := Classical.choose_spec hx
    exact {
      toFun := fun p => ⟨fun i => ⟨combine u v p.1.val p.2.val i,
        (V F _).add_mem (mul_trunc p.1.property (le_tripleMaxDeg u i))
          (mul_trunc p.2.property (le_tripleMaxDeg v i))⟩, h.dot_combine _ _⟩
      invFun := fun y =>
        let hy := h.short hc y.property (fun i => (y.val i).property)
        (⟨_,hy.1⟩,⟨_,hy.2⟩)
      left_inv := fun p => Prod.ext
        (Subtype.ext (h.recover hc p.1.val p.2.val).1)
        (Subtype.ext (h.recover hc p.1.val p.2.val).2)
      right_inv := fun y => Subtype.ext (funext fun i =>
        Subtype.ext (congrFun (h.cramer hc y.property) i))
    }

theorem Reduced.card_fiber [Fintype F] (h : Reduced x u v) (hx : IsPrimitiveTriple x) (k : ℕ) :
    Nat.card (Fiber x k) = (Fintype.card F)^((k-tripleMaxDeg u)+(k-tripleMaxDeg v)) := by
  rw [←Nat.card_congr (h.param hx k),Nat.card_eq_fintype_card,Fintype.card_prod,
    card_V,card_V,pow_add]

theorem Reduced.only_short (h : Reduced x u v) (hc : dot3 c x = 1)
    (hy : dot3 x y = 0) (ht : ∀ i, y i ∈ V F k) (hk : k ≤ tripleMaxDeg v) :
    ∃ a : F[X], y = fun i => a*u i := by
  have h' := (h.short hc hy ht).2
  rw [Nat.sub_eq_zero_of_le hk, mem_V_zero_iff] at h'
  refine ⟨dot3 c (cross3 y v), ?_⟩
  have e := h.cramer hc hy
  rw [h'] at e
  funext i
  simpa only [combine,zero_mul,add_zero] using congrFun e.symm i

theorem Reduced.long_lt (h : Reduced x u v) (hx : IsPrimitiveTriple x)
    {y z : TripleBox F k} (hy : dot3 x (tripleVal y) = 0) (hz : dot3 x (tripleVal z) = 0)
    (hind : cross3 (tripleVal y) (tripleVal z) ≠ 0) : tripleMaxDeg v < k := by
  by_contra! hle
  obtain ⟨c,hc⟩ := hx
  obtain ⟨a,ha⟩ := h.only_short hc hy (fun i => (y i).property) hle
  obtain ⟨b,hb⟩ := h.only_short hc hz (fun i => (z i).property) hle
  apply hind
  rw [ha,hb]
  funext i
  fin_cases i <;> simp [cross3] <;> ring

end PaperThree.Syzygy
end
#print axioms PaperThree.Syzygy.Reduced.card_fiber
#print axioms PaperThree.Syzygy.Reduced.long_lt
