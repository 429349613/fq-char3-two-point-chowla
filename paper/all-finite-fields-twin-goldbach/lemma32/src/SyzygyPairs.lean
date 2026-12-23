import SyzygyKernel

/-! Count the independent pairs by the height of their primitive normal.
The upper cutoff is arbitrary, even when it exceeds the side of the
syzygy box. The normal itself is included in the count. -/
open scoped Classical Polynomial
open Polynomial OddTwin OddTwin.Char3SingleRowAndReflection OddTwin.Char3SingleRowEngine
open Finset
noncomputable section
namespace PaperThree.Syzygy
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {F : Type*} [Field F] [Fintype F] {m k r : ℕ}

def row (x : TripleBox F m) (k : ℕ) : Finset (TripleBox F k) :=
  univ.filter (fun y => dot3 (tripleVal x) (tripleVal y) = 0)

def useful (x : TripleBox F m) (k : ℕ) : Prop :=
  IsPrimitiveTriple (tripleVal x) ∧ ∃ y ∈ row x k, ∃ z ∈ row x k,
    cross3 (tripleVal y) (tripleVal z) ≠ 0

theorem useful_exact {x : TripleBox F m} (h : useful x k) :
    tripleMaxDeg (tripleVal x) < 2*k ∧
    (row x k).card = (Fintype.card F)^(2*k-tripleMaxDeg (tripleVal x)) := by
  obtain ⟨hx,y,hy,z,hz,hind⟩ := h
  obtain ⟨u,v,h⟩ := reduced_exists (primitive_ne_zero hx)
  have ht := h.long_lt hx (mem_filter.mp hy).2 (mem_filter.mp hz).2 hind
  have hr := h.sorted
  have hd := h.height
  constructor
  · omega
  · have he : (row x k).card = Nat.card (Fiber (tripleVal x) k) := by
      rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
      congr 1
    rw [he,h.card_fiber hx]
    congr 1
    omega

theorem slice_count (S : Finset (TripleBox F m)) (h : ∀ x ∈ S, tripleMaxDeg (tripleVal x) ≤ r) :
    S.card ≤ (Fintype.card F)^(3*r+3) := by
  let f : S → TripleBox F (r+1) := fun x i => ⟨tripleVal x.val i,
    box_of_lt (Nat.lt_succ_of_le ((le_tripleMaxDeg _ i).trans (h _ x.property)))⟩
  have hf : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    funext i
    have hxy := congrArg Subtype.val (congrFun he i)
    exact Subtype.ext hxy
  simpa only [Fintype.card_coe,card_tripleBox,mul_add,mul_one] using Fintype.card_le_of_injective f hf

theorem geom {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    ∑ r ∈ range (n+1), q^r ≤ q^(n+1) := by
  induction n with
  | zero => simp; omega
  | succ n ih =>
    rw [sum_range_succ]
    have h := Nat.mul_le_mul_right (q^(n+1)) hq
    rw [←pow_succ'] at h
    omega

theorem independent_card (m k M : ℕ) :
    (univ.filter (fun t : TripleBox F m × TripleBox F k × TripleBox F k =>
      IsPrimitiveTriple (tripleVal t.1) ∧ dot3 (tripleVal t.1) (tripleVal t.2.1) = 0 ∧
      dot3 (tripleVal t.1) (tripleVal t.2.2) = 0 ∧
      cross3 (tripleVal t.2.1) (tripleVal t.2.2) ≠ 0 ∧
      tripleMaxDeg (tripleVal t.1) ≤ M)).card ≤
    (Fintype.card F)^(4*k+M+4) := by
  let q := Fintype.card F
  let S := fun r : ℕ => univ.filter (fun x : TripleBox F m =>
    useful x k ∧ tripleMaxDeg (tripleVal x) = r)
  let pairs := fun x : TripleBox F m => ({x} : Finset _) ×ˢ (row x k ×ˢ row x k)
  have hb (r : ℕ) : (∑ x ∈ S r, (pairs x).card) ≤ q^(4*k+3)*q^r := by
    by_cases h : (S r).Nonempty
    · obtain ⟨x,hx⟩ := h
      obtain ⟨hu,hr⟩ := (mem_filter.mp hx).2
      have hk := (useful_exact hu).1
      have hs : (S r).card ≤ q^(3*r+3) :=
        slice_count _ (fun _ e => (mem_filter.mp e).2.2.le)
      calc
        _ = ∑ _ ∈ S r, q^(4*k-2*r) := by
          refine sum_congr rfl fun y e => ?_
          obtain ⟨he,he'⟩ := (mem_filter.mp e).2
          unfold pairs
          rw [card_product,card_singleton,one_mul,card_product,(useful_exact he).2,
            he',←pow_add]
          dsimp only [q]
          congr 1
          omega
        _ ≤ q^(3*r+3)*q^(4*k-2*r) := by
          rw [sum_const,smul_eq_mul]
          exact Nat.mul_le_mul_right _ hs
        _ = q^(4*k+3)*q^r := by rw [←pow_add,←pow_add]; congr 1; omega
    · rw [not_nonempty_iff_eq_empty.mp h,sum_empty];exact Nat.zero_le _
  refine (card_le_card (t:= (range (M+1)).biUnion fun r => (S r).biUnion pairs) ?_).trans ?_
  · intro t ht
    obtain ⟨hx,hy,hz,hi,hr⟩ := (mem_filter.mp ht).2
    have hy' : t.2.1 ∈ row t.1 k := mem_filter.mpr ⟨mem_univ _,hy⟩
    have hz' : t.2.2 ∈ row t.1 k := mem_filter.mpr ⟨mem_univ _,hz⟩
    have hu : useful t.1 k := ⟨hx,t.2.1,hy',t.2.2,hz',hi⟩
    exact mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le hr),
      mem_biUnion.mpr ⟨t.1,mem_filter.mpr ⟨mem_univ _,hu,rfl⟩,
      mem_product.mpr ⟨mem_singleton_self _,mem_product.mpr ⟨hy',hz'⟩⟩⟩⟩
  · calc
      _ ≤ ∑ r ∈ range (M+1), ∑ x ∈ S r, (pairs x).card :=
        card_biUnion_le.trans (sum_le_sum fun _ _ => card_biUnion_le)
      _ ≤ ∑ r ∈ range (M+1), q^(4*k+3)*q^r := sum_le_sum fun r _ => hb r
      _ ≤ q^(4*k+3)*q^(M+1) := by
        rw [← mul_sum]
        exact Nat.mul_le_mul_left _ (geom Fintype.one_lt_card _)
      _ = _ := by rw [←pow_add];dsimp only [q]; congr 1; omega

end PaperThree.Syzygy
end
#print axioms PaperThree.Syzygy.independent_card
