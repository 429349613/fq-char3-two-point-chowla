-- SPDX-License-Identifier: Apache-2.0
import ClosedOnto

/- Adapted from FfsumOdd.CriticalBilinear and UnitWindows. The left
   set is restricted by primitive coordinates, allowing nonsquarefree
   synthesized polynomials. -/
open OddCarrier OddGoldbach OddGoldbach.Critical Polynomial Finset
open scoped Classical
noncomputable section
namespace PaperThree.Lattice
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {p : ℕ} [ctx : OddCarrier.Data p]
variable {B u v : Poly} {U V : Fin 𝓹 → Poly} {w z d j e h : ℕ}

variable {x : Tri} {h3 : 𝓹 = 3} {S T : Finset Poly} {W : Poly → ℝ} {M : Poly}
    {n r k l : ℕ} {C E : ℝ}

def primitiveLeft (U : Fin 𝓹 → Poly) (f : Poly) : Prop :=
  ∀ x, synth U x = f → primitiveCoordinates x

theorem squarefree_primitive (U : Fin 𝓹 → Poly) (f : Poly) (hf : Squarefree f) :
    primitiveLeft U f := by
  rintro x rfl
  exact fun _ => primitive_of_squarefree U x hf

theorem primitive_synth_iff (hm : B.Monic) (hp : paired B U V) (x : Fin 𝓹 → Poly) :
    primitiveLeft U (synth U x) ↔ primitiveCoordinates x :=
  ⟨fun h => h x rfl,fun h _ hy => (hp.symm.injective hm.ne_zero hy).symm ▸ h⟩

theorem primitive_range (hm : B.Monic) (hd : Matched B u v U V) (hp : paired B U V)
    (hu : Balanced B u e) (hv : Balanced B v e)
    (hf : monicAt (B.natDegree+w) (synthT h3 U x)) (hs : primitiveLeft U (synthT h3 U x)) :
    ∃ m ∈ Icc ((w-e)/3) ((w+e)/3), x ∈ normals m := by
  have hx : x ≠ 0 := fun h => hf.1.ne_zero (h.symm ▸ synthT_zero h3 U)
  obtain ⟨m,hq⟩ := peak_exists hx
  obtain ⟨i,hi,he⟩ := hq.2
  obtain ⟨a,rfl⟩ := (finCongr h3).surjective i
  obtain ⟨j,hj,hj'⟩ := pivot_exists hm hd hp (x := fromTri h3 x) hf
  have hu' := hu _ (hd.left.congr a) (hd.left.monic a).ne_zero
  have hv' := hv _ (hd.rightJet j) (hd.rightMonic j).ne_zero
  have h₁ := (left_degree hm hd hp (fromTri h3 x) a hi).trans hf.2.le
  have h₂ := short_degree (mem_triBox.mp hq.1 (finCongr h3 j)) hj
  have h₃ := hd.degrees j
  change (fromTri h3 x a).natDegree = m at he
  change (fromTri h3 x j).natDegree < m+1 at h₂
  rw [he] at h₁
  have hh : (U j).natDegree + 3 * (fromTri h3 x j).natDegree = B.natDegree+w := by
    simpa only [show ∀ t, 𝓹*t = 3*t from fun t => by rw [h3]] using hj'
  have hh' : (U a).natDegree + 3*m ≤ B.natDegree+w := by
    rw [← h3]
    exact h₁
  exact ⟨m,mem_Icc.mpr (by constructor <;> omega),mem_normals.mpr
    ⟨fun _ h => hs (fromTri h3 x) rfl _ (fun i => h _),hq⟩⟩

theorem primitive_square (h3 : 𝓹 = 3) (hm : B.Monic) (hs : Squarefree B) (ha : dual B u v)
    (hd : Matched B u v U V) (hp : paired B U V)
    (hu : Balanced B u e) (hv : Balanced B v e)
    (hS : ∀ f ∈ S, monicAt (B.natDegree+w) f ∧ primitiveLeft U f ∧ jet B u f)
    (hT : ∀ f ∈ T, monicAt h f ∧ jet B v f)
    (hc : ∀ D : Poly, D.Monic → D.natDegree < r → IsCoprime D B)
    (hn : n+e ≤ B.natDegree+3*((w-e)/3-k))
    (hk : h+e < B.natDegree+3*k) (hl : k ≤ (w-e)/3+1)
    (ht : PolyProjected T W n r E) (he : 0 ≤ E)
    (hw : ∀ f ∈ T, |W f| ≤ C) (d : ℕ) :
    (∑ f ∈ S, polyRow B T W f ^ 2) ≤
      (((w+e)/3+1:ℕ):ℝ) * errorBoundThree ((w+e)/3) k r d T.card C E := by
  choose! X hX using fun f hf => liftTri h3 (hd.exists_left hp hm hs ha (hS f hf).2.2)
  let I := Icc ((w-e)/3) ((w+e)/3)
  let F := fun x => polyRow B T W (synthT h3 U x) ^ 2
  have hsub : S.image X ⊆ I.biUnion normals := by
    intro x hx
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hx
    apply mem_biUnion.mpr
    exact primitive_range hm hd hp hu hv (by rw [hX f hf]; exact (hS f hf).1)
      (by rw [hX f hf]; exact (hS f hf).2.1)
  have hlevel (m : ℕ) (hm' : m ∈ I) :
      (∑ x ∈ normals m, F x) ≤ errorBoundThree ((w+e)/3) k r d T.card C E := by
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hm'
    have hmin (i) := hv _ (hd.rightJet i) (hd.rightMonic i).ne_zero
    exact (poly_square_level h3 hm hs ha hd hp hT hc
      (fun i => by have := hmin i; omega) (fun i => by have := hmin i; omega)
      (by omega : k ≤ m+1) ht he hw d).trans (errorBoundThree_mono hhi _ _ _ _ _ _)
  calc
    _ = ∑ x ∈ S.image X, F x := by
      rw [sum_image (coordinate_inj hX)]
      exact sum_congr rfl fun f hf => by simp only [F,hX f hf]
    _ ≤ ∑ x ∈ I.biUnion normals, F x :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
    _ = ∑ m ∈ I, ∑ x ∈ normals m, F x := sum_biUnion (normals_disjoint I)
    _ ≤ ∑ _ ∈ I, errorBoundThree ((w+e)/3) k r d T.card C E := sum_le_sum hlevel
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have hbound : 0 ≤ errorBoundThree ((w+e)/3) k r d T.card C E := by
        have h₀ := hlevel ((w+e)/3) (mem_Icc.mpr ⟨by omega,le_rfl⟩)
        exact (sum_nonneg fun _ _ => sq_nonneg _).trans h₀
      apply mul_le_mul_of_nonneg_right _ hbound
      apply Nat.cast_le.mpr
      unfold I
      rw [Nat.card_Icc]
      omega

theorem primitive_class_square (h3 : 𝓹 = 3) (hm : B.Monic) (hs : Squarefree B) (hd : dual B u v)
    (hUV : Matched B u v U V) (hpV : paired B U V)
    (hu : Balanced B u e) (hv : Balanced B v e)
    (hS : ∀ f ∈ S, f ∈ monicJet B u w ∧ primitiveLeft U f)
    (hM : M.Monic) (hB : IsCoprime B M)
    (hw : j+𝓹*M.natDegree+e ≤ w) (hz : j+𝓹*M.natDegree+e ≤ z)
    (hc : ∀ D : Poly, D.Monic → D.natDegree < r → IsCoprime D B)
    (hn : Transfer B.natDegree w e n k r) (hn' : n+j ≤ B.natDegree+z)
    (hk : z+e < 𝓹*k) (hl : k ≤ (w-e)/𝓹+1)
    (ht : PolyProjected (monicJet B v z) W n (r+M.natDegree) E) (he : 0 ≤ E)
    (hW : ∀ f ∈ monicJet B v z, |W f| ≤ C) (K : Poly) (d : ℕ) :
    (∑ f ∈ S, classError B v M K z j W f ^ 2) ≤ classBound w z j e k r d M C E := by
  let L := (((w+e)/𝓹+1:ℕ):ℝ) * errorBound ((w+e)/𝓹) k r d (𝓺^z) C E
  let F := fun f => if f ∈ S then classError B v M K z j W f ^ 2 else 0
  -- 逐个固定块处理，以该块的一个格内中心 A 作为左测试代表。
  have hA (A) (ha : A ∈ monicJet B u w) :
      (∑ f ∈ jetCell B u M A w j, F f) ≤ L := by
    let X := (jetCell B u M A w j).filter fun f => f ∈ S
    have hX (f) (hf : f ∈ X) : monicAt (B.natDegree+w) f ∧ primitiveLeft U f ∧ jet B u f := by
      obtain ⟨hf,hq⟩ := hS f (mem_filter.mp hf).2
      exact ⟨(mem_monicJet.mp hf).1,hq,(mem_monicJet.mp hf).2⟩
    have hp := projected_masked (mem_monicJet.mp ha).1 hM
      (by omega : j+𝓹*M.natDegree ≤ z) hn' ht K
    have hn₀ := hn
    have hl₀ := hl
    have hk₀ := hk
    rw [Transfer,ite_eq_left h3] at hn₀
    rw [h3] at hl₀ hk₀
    have h := primitive_square h3 hm hs hd hUV hpV hu hv hX
      (fun _ hg => mem_monicJet.mp hg) hc hn₀ (by omega : B.natDegree+z+e < B.natDegree+3*k)
      hl₀ hp he (C:=C) (fun g hg => masked_le (hW g hg) _ _ _ _ _ _ _) d
    unfold L errorBound
    rw [ite_eq_left h3,h3]
    rw [monic_jet_size hm hs hd.symm hu (by omega : e ≤ z)] at h
    unfold F
    rw [← sum_filter]
    refine le_trans (le_of_eq ?_) h
    refine sum_congr rfl fun f hf => ?_
    rw [class_error_row (mem_filter.mp hf).1 (by omega : j ≤ w)
      (by omega : j+𝓹*M.natDegree ≤ z)]
  have hsum := sum_le_sum hA
  rw [sum_cells hm hs hd.symm hv hB hM hw,sum_const,
    monic_jet_size hm hs hd hv (by omega : e ≤ w),nsmul_eq_mul] at hsum
  have hF : (∑ f ∈ monicJet B u w, F f) = ∑ f ∈ S, classError B v M K z j W f ^ 2 := by
    unfold F
    rw [← sum_filter]
    have hsub : (monicJet B u w).filter (fun f => f ∈ S) = S := by
      ext f
      rw [mem_filter]
      exact and_iff_right_of_imp fun hf => (hS f hf).1
    rw [hsub]
  rw [hF,Nat.cast_pow] at hsum
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < (𝓺:ℝ)^(w-j-𝓹*M.natDegree))).mp
  refine hsum.trans (le_of_eq ?_)
  change (𝓺:ℝ)^w * L = (𝓺:ℝ)^(w-j-𝓹*M.natDegree) * ((𝓺:ℝ)^(j+𝓹*M.natDegree) * L)
  rw [← mul_assoc ((𝓺:ℝ)^(w-j-𝓹*M.natDegree)) _ L,← pow_add,show w-j-𝓹*M.natDegree+(j+𝓹*M.natDegree) = w by omega]

#print axioms primitive_synth_iff
#print axioms primitive_square
#print axioms primitive_class_square
end PaperThree.Lattice
end
