import SyzygyPairs

/-! Unrestricted height cuts. Both zero vectors are retained. All estimates
allow nonuniform real weights, including indicators of prescribed data. -/
open scoped Classical Polynomial
open Polynomial OddTwin OddTwin.Char3SingleRowAndReflection OddTwin.Char3SingleRowEngine
open Finset
noncomputable section
namespace PaperThree.Syzygy
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {F : Type*} [Field F] [Fintype F] {m k : ℕ}

abbrev Event (F : Type*) [Field F] (m k : ℕ) := TripleBox F m × TripleBox F k × TripleBox F k

def events (F : Type*) [Field F] [Fintype F] (m k : ℕ) : Finset (Event F m k) :=
  univ.filter fun t => IsPrimitiveTriple (tripleVal t.1) ∧
    dot3 (tripleVal t.1) (tripleVal t.2.1) = 0 ∧
    dot3 (tripleVal t.1) (tripleVal t.2.2) = 0

def wedge (t : Event F m k) : Vec F := cross3 (tripleVal t.2.1) (tripleVal t.2.2)

def high (M : ℕ) (t : Event F m k) : Prop :=
  wedge t ≠ 0 ∧ M < tripleMaxDeg (tripleVal t.1)

theorem prop_count (hkm : k ≤ m) :
    ((events F m k).filter fun t => wedge t = 0).card ≤
      2*k*(Fintype.card F)^(2*m+2*k+3)+(Fintype.card F)^(3*m) := by
  let T := (univ : Finset (Event F m k)).filter fun t =>
    tripleVal t.2.1 ≠ 0 ∧ cross3 (tripleVal t.2.1) (tripleVal t.2.2) = 0 ∧
    dot3 (tripleVal t.1) (tripleVal t.2.1) = 0 ∧
    dot3 (tripleVal t.1) (tripleVal t.2.2) = 0
  let sw := fun t : Event F m k => (t.1,t.2.2,t.2.1)
  let Z := (univ : Finset (TripleBox F m)).image (fun x => (x,(0 : TripleBox F k),(0 : TripleBox F k)))
  have ht : T.card ≤ k*(Fintype.card F)^(2*m+2*k+3) := by
    have hh := card_proportional_syzygy_triples_le (F:=F) hkm
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at hh
    exact hh
  have hz : Z.card ≤ (Fintype.card F)^(3*m) :=
    card_image_le.trans (by rw [card_univ,card_tripleBox])
  have cover : ((events F m k).filter fun t => wedge t = 0) ⊆ (T ∪ T.image sw) ∪ Z := by
    intro t h
    obtain ⟨h',hc⟩ := mem_filter.mp h
    obtain ⟨_,hy,hy'⟩ := (mem_filter.mp h').2
    by_cases e : tripleVal t.2.1 = 0
    · by_cases e' : tripleVal t.2.2 = 0
      · have hzero {y : TripleBox F k} (h : tripleVal y = 0) : y = 0 :=
          funext fun i => Subtype.ext (congrFun h i)
        exact mem_union_right _ (mem_image.mpr ⟨t.1,mem_univ _,Prod.ext rfl (Prod.ext (hzero e).symm (hzero e').symm)⟩)
      · have hr : cross3 (tripleVal t.2.2) (tripleVal t.2.1) = 0 := by
          rw [cross3_anticomm,show cross3 (tripleVal t.2.1) (tripleVal t.2.2) = 0 from hc,neg_zero]
        exact mem_union_left _ (mem_union_right _ (mem_image.mpr
          ⟨sw t,mem_filter.mpr ⟨mem_univ _,e',hr,hy',hy⟩,rfl⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,e,hc,hy,hy'⟩))
  refine (card_le_card cover).trans ((card_union_le _ _).trans ?_)
  apply Nat.add_le_add _ hz
  refine (card_union_le _ _).trans ?_
  rw [mul_assoc, two_mul]
  exact Nat.add_le_add ht (card_image_le.trans ht)

def cost (q m k M : ℕ) := 2*k*q^(2*m+2*k+3)+q^(3*m)+q^(4*k+M+4)

theorem low_count (hkm : k ≤ m) (M : ℕ) :
    ((events F m k).filter fun t => ¬high M t).card ≤ cost (Fintype.card F) m k M := by
  let T := (univ : Finset (Event F m k)).filter fun t =>
    IsPrimitiveTriple (tripleVal t.1) ∧ dot3 (tripleVal t.1) (tripleVal t.2.1) = 0 ∧
      dot3 (tripleVal t.1) (tripleVal t.2.2) = 0 ∧
      cross3 (tripleVal t.2.1) (tripleVal t.2.2) ≠ 0 ∧
      tripleMaxDeg (tripleVal t.1) ≤ M
  have cover : ((events F m k).filter fun t => ¬high M t) ⊆
      ((events F m k).filter fun t => wedge t = 0) ∪ T := by
    intro t h
    obtain ⟨h',hn⟩ := mem_filter.mp h
    obtain ⟨hx,ha,hb⟩ := (mem_filter.mp h').2
    by_cases he : wedge t = 0
    · exact mem_union_left _ (mem_filter.mpr ⟨h',he⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hx,ha,hb,he,le_of_not_gt
      (fun hgt => hn ⟨he,hgt⟩)⟩)
  exact (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add (prop_count hkm) (independent_card m k M)))

theorem moment_split (hkm : k ≤ m) (M : ℕ)
    (W : Event F m k → ℝ) {B : ℝ} (hb : 0 ≤ B)
    (hW : ∀ t ∈ events F m k, W t ≤ B) :
    (∑ t ∈ events F m k, W t) ≤ B * cost (Fintype.card F) m k M +
      ∑ t ∈ (events F m k).filter (high M), W t := by
  conv_lhs => rw [←sum_filter_add_sum_filter_not (s:=events F m k) (p:=high M),add_comm]
  apply add_le_add_left
  refine (sum_le_sum (g:=fun _ => B) (fun t h => hW t (mem_filter.mp h).1)).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast low_count (F:=F) hkm M) hb

theorem full_bound (hkm : k ≤ m)
    (W : Event F m k → ℝ) {B : ℝ} (hb : 0 ≤ B)
    (hW : ∀ t ∈ events F m k, W t ≤ B) :
    (∑ t ∈ events F m k,W t) ≤ B * cost (Fintype.card F) m k m := by
  have he : (events F m k).filter (high m) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro t ht
    obtain ⟨hp,_,hm⟩ := mem_filter.mp ht
    obtain ⟨i,hi,hi'⟩ :=
      exists_coord_eq_tripleMaxDeg (primitive_ne_zero (mem_filter.mp hp).2.1)
    have h := box_lt (show tripleVal t.1 i ∈ V F m from (t.1 i).property) hi
    omega
  simpa only [he,sum_empty,add_zero] using moment_split hkm m W hb hW

end PaperThree.Syzygy
end
#print axioms PaperThree.Syzygy.moment_split
#print axioms PaperThree.Syzygy.full_bound
