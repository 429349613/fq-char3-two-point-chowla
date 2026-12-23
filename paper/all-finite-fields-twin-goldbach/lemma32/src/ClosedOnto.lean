import Conjectures.Goldbach.FfsumOdd.WindowSupply

/- Coordinate form of the exact dual lattice estimates in the community
   CriticalSpaces proof. Count all primitive coordinates including those
   for which the synthesized left polynomial is not squarefree. -/
open OddCarrier OddGoldbach OddGoldbach.Critical Polynomial Finset
open scoped Classical
noncomputable section
namespace PaperThree.Lattice
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {p : ℕ} [ctx : OddCarrier.Data p]
variable {B u v : Poly} {U V : Fin 𝓹 → Poly} {w z d j e h : ℕ}

def primitiveCoordinates (x : Fin 𝓹 → Poly) : Prop :=
  ∀ D : Poly, (∀ i, D ∣ x i) → IsUnit D

def hits (V x : Fin 𝓹 → Poly) (h a : ℕ) : Prop :=
  ∀ t : Poly, t.degree < a → ∃ y : Fin 𝓹 → Poly,
    (synth V y).degree < h ∧ (∑ i, x i*y i) = t

lemma hits_of_covers (hm : B.Monic) (hs : Squarefree B) (ha : dual B u v)
    (hd : Matched B u v U V) (hp : paired B U V)
    {x : Fin 𝓹 → Poly} {a : ℕ} (hc : Covers B v (synth U x) h a) :
    hits V x h a := by
  intro t ht
  obtain ⟨g,hg,hl,he⟩ := hc t ht
  obtain ⟨y,rfl⟩ := hd.exists_right hp hm hs ha hg
  rw [hp.dot] at he
  exact ⟨y,hl,mul_left_cancel₀ hm.ne_zero he⟩

theorem exceptional (h3 : 𝓹 = 3) (hm : B.Monic) (hs : Squarefree B)
    (ha : dual B u v) (hd : Matched B u v U V) (hp : paired B U V)
    (hu : Balanced B u e) (he : e ≤ z) (hz : z ≤ w)
    (T : Finset (Fin 𝓹 → Poly))
    (ht : ∀ x ∈ T, primitiveCoordinates x ∧ monicAt (B.natDegree+w) (synth U x) ∧
      ¬hits V x (B.natDegree+z) ((w+z)/3)) :
    T.card * 𝓺^z ≤ 𝓺^(w+(w+z)/3+2*e+8) := by
  let L := (w+e)/3+1
  let k := (z-e)/3
  have hl (i) : B.natDegree+w < (U i).natDegree + 𝓹*L := by
    have hu' := hu _ (hd.left.congr i) (hd.left.monic i).ne_zero
    rw [h3]
    unfold L
    omega
  have hk (i) : (V i).natDegree + 𝓹*k ≤ B.natDegree+z+(𝓹-1) := by
    have hu' := hu _ (hd.left.congr i) (hd.left.monic i).ne_zero
    have hdeg := hd.degrees i
    rw [h3] at hdeg ⊢
    unfold k
    omega
  let I := (univ : Finset (Fin 𝓹)) ×ˢ vectors L
  let S := fun r : Fin 𝓹 × Poly => T.filter fun x =>
    x r.1 = r.2 ∧ pivot U x (B.natDegree+w) r.1
  have hsub : T ⊆ I.biUnion S := by
    intro x hx
    obtain ⟨i,hi⟩ := pivot_exists hm hd hp (ht x hx).2.1
    exact mem_biUnion.mpr ⟨(i,x i), mem_product.mpr ⟨mem_univ _,
      mem_vectors.mpr (left_window hm hd hp (ht x hx).2.1 hl i)⟩,
      mem_filter.mpr ⟨hx,rfl,hi⟩⟩
  have hbound (r : Fin 𝓹 × Poly) (_ : r ∈ I) :
      (S r).card ≤ 𝓺^(L+(𝓹-1)*(L-k)) := by
    by_cases hn : (S r).Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
      exact Nat.zero_le _
    obtain ⟨x,hx⟩ := hn
    obtain ⟨hxt,hxi,hpiv⟩ := mem_filter.mp hx
    have hr : r.2 ≠ 0 := hxi ▸ hpiv.1
    have hrL : r.2.natDegree ≤ L := by
      have hh := left_window hm hd hp (ht x hxt).2.1 hl r.1
      rw [hxi,degree_eq_natDegree hr] at hh
      exact (show r.2.natDegree<L by exact_mod_cast hh).le
    apply le_trans _ (Nat.pow_le_pow_right order_pos (Nat.add_le_add_right hrL _))
    apply count_failed (k:=k) hr hrL _ r.1
    · exact fun y hy => left_window hm hd hp (ht y (mem_filter.mp hy).1).2.1 hl
    · exact fun y hy => (mem_filter.mp hy).2.1
    intro y hy
    obtain ⟨hyt,hyi,hyp⟩ := mem_filter.mp hy
    obtain ⟨hpr,hym,hbad⟩ := ht y hyt
    refine ⟨hpr,?_⟩
    rw [←hyi]
    intro hmap
    apply hbad
    apply hits_of_covers hm hs ha hd hp
    exact covers_of_map hm hd hp hym hyp (by rw [h3];omega) (by rw [h3];omega) hk hmap
  have hI : I.card ≤ 𝓺^(1+L) := by
    unfold I
    rw [card_product,card_univ,Fintype.card_fin,card_vectors,pow_add 𝓺 1 L,pow_one]
    exact Nat.mul_le_mul_right _ char_le_order
  have hc := (card_le_card hsub).trans ((card_biUnion_le_card_mul I S _ hbound).trans
    (Nat.mul_le_mul_right _ hI))
  refine le_trans (Nat.mul_le_mul_right (𝓺^z) hc) ?_
  rw [←pow_add,←pow_add,h3]
  apply Nat.pow_le_pow_right order_pos
  unfold L k
  omega

theorem exceptional_digits (h3 : 𝓹 = 3) (hm : B.Monic) (hs : Squarefree B)
    (ha : dual B u v) (hd : Matched B u v U V) (hp : paired B U V)
    (hu : Balanced B u e) (hz : z=d/3+j) (hwd : w+z=d) (hzw : z ≤ w)
    (he : e+h ≤ z) (T : Finset (Fin 𝓹 → Poly))
    (ht : ∀ x ∈ T, primitiveCoordinates x ∧ monicAt (B.natDegree+w) (synth U x) ∧
      ¬hits V x (B.natDegree+(z-h)) ((d-h)/3)) :
    T.card * 𝓺^j ≤ 𝓺^(w+2*e+h+8) := by
  have hc := exceptional h3 hm hs ha hd hp hu (z:=z-h) (w:=w) (by omega) (by omega) T
    (by rw [show w+(z-h)=d-h by omega];exact ht)
  apply le_of_mul_le_mul_right _ (Nat.pow_pos (n:=z-h) order_pos)
  rw [mul_right_comm T.card,←pow_add]
  refine (Nat.mul_le_mul_right _ hc).trans ?_
  rw [←pow_add]
  exact Nat.pow_le_pow_right order_pos (by omega)

#print axioms hits_of_covers
#print axioms exceptional
#print axioms exceptional_digits
end PaperThree.Lattice
end
