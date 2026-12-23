import ClosedGood

open OddTwin.Char3SingleRowEngine OddTwin.Char3SingleRowAndReflection
open PaperThree.Syzygy (events Event)
open OddCarrier OddGoldbach OddGoldbach.Critical OddGoldbach.Windows
open OddGoldbach.Cost Polynomial Finset
open scoped Classical
noncomputable section
namespace PaperThree.Lattice
set_option maxHeartbeats 3100000
set_option maxRecDepth 13000
variable {p : ℕ} [ctx : OddCarrier.Data p]
variable {B u v M K : Poly} {U V : Fin 𝓹 → Poly} {w z j h m l t r y d : ℕ}

theorem prim_triple (h3 : 𝓹 = 3) {x : Tri}
    (hx : primitiveCoordinates (fromTri h3 x)) : IsPrimitiveTriple x := by
  have hx₀ : x ≠ 0 := by
    intro h
    have h₀ := hx 0 (by intro i;change (0:Poly) ∣ x (finCongr h3 i);rw [h];exact dvd_zero _)
    exact h₀.ne_zero rfl
  obtain ⟨g,u,_,hu,he⟩ := exists_primitive_content_factor hx₀
  have hg := hx g (by
    intro i
    change g ∣ x (finCongr h3 i)
    rw [he,Pi.smul_apply,smul_eq_mul]
    exact dvd_mul_right _ _)
  obtain ⟨g',hgg'⟩ := isUnit_iff_dvd_one.mp hg
  obtain ⟨c,hc⟩ := hu
  rw [he]
  refine ⟨g' • c,?_⟩
  calc
    _ = (g*g')*dot3 c u := by simp only [dot3,Pi.smul_apply,smul_eq_mul];ring
    _ = 1 := by rw [←hgg',hc,one_mul]

theorem triple_count (h3 : 𝓹 = 3) {e : ℕ} (hm : B.Monic) (hs : Squarefree B)
    (ha : dual B u v) (hd : Matched B u v U V) (hp : paired B U V)
    (hu : Balanced B u e) (hv : Balanced B v e)
    (S : Finset Poly) (hS : ∀ f ∈ S, f ∈ monicJet B u w ∧ primitiveLeft U f)
    (M K : Poly) (z h : ℕ) :
    (∑ f ∈ S, (rightChoices B v M K z h f).card ^ 2) ≤
      (events 𝓚 (length w e) (length z e)).card := by
  let R := rightChoices B v M K z h
  let T := S.sigma fun f => R f ×ˢ R f
  have he : T.card = ∑ f ∈ S, (R f).card ^ 2 := by simp [T,card_sigma,card_product,pow_two]
  have hc (f g : Poly) (hg : g ∈ R f) :
      g ∈ monicJet B v z ∧ cartier (polar B * (f*g)) = 0 := by
    obtain ⟨hm,hv,_,hc⟩ := mem_filter.mp hg
    exact ⟨mem_filter.mpr ⟨hm,hv⟩,hc⟩
  have hX₀ (f : Poly) (hf : f ∈ S) :
      ∃ x : TripleBox 𝓚 (length w e), synthT h3 U (tripleVal x) = f := by
    obtain ⟨hf₁,hf₂⟩ := mem_monicJet.mp (hS f hf).1
    obtain ⟨x,he⟩ := liftTri h3 (hd.exists_left hp hm hs ha hf₂)
    obtain ⟨y,hy,_⟩ := box_left h3 hm hd hp hu x (he.symm ▸ hf₁)
    exact ⟨y,by rw [hy,he]⟩
  have hY₀ (f : Poly) (hf : f ∈ monicJet B v z) :
      ∃ x : TripleBox 𝓚 (length z e), synthT h3 V (tripleVal x) = f := by
    obtain ⟨hf₁,hf₂⟩ := mem_monicJet.mp hf
    obtain ⟨x,he⟩ := liftTri h3 (hd.exists_right hp hm hs ha hf₂)
    obtain ⟨y,hy,_⟩ := box_right h3 hm hd hp hv x (he.symm ▸ hf₁)
    exact ⟨y,by rw [hy,he]⟩
  choose! X hX using hX₀
  choose! Y hY using hY₀
  have hdot (f g : Poly) (hf : f ∈ S) (hg : g ∈ R f) :
      dot3 (tripleVal (X f)) (tripleVal (Y g)) = 0 := by
    rw [← kernel h3 hm hp,hX f hf,hY g (hc f g hg).1]
    exact (hc f g hg).2
  change (∑ f ∈ S, (R f).card ^ 2) ≤ _
  rw [←he]
  apply card_le_card_of_injOn (fun p => (X p.1, Y p.2.1, Y p.2.2))
  · rintro ⟨f,g,t⟩ hfgt
    obtain ⟨hf,hgt⟩ := mem_sigma.mp hfgt
    obtain ⟨hg,ht⟩ := mem_product.mp hgt
    refine mem_filter.mpr ⟨mem_univ _,prim_triple h3 ?_,hdot f g hf hg,hdot f t hf ht⟩
    exact (hS f hf).2 _ (hX f hf)
  rintro ⟨f,g,t⟩ hfgt ⟨f',g',t'⟩ hfgt' hEq
  obtain ⟨hf,hgt⟩ := mem_sigma.mp hfgt
  obtain ⟨hf',hgt'⟩ := mem_sigma.mp hfgt'
  obtain ⟨hg,ht⟩ := mem_product.mp hgt
  obtain ⟨hg',ht'⟩ := mem_product.mp hgt'
  change (X f,Y g,Y t) = (X f',Y g',Y t') at hEq
  have ef : f = f' := by rw [← hX f hf,← hX f' hf',(Prod.mk.inj hEq).1]
  have eg : g = g' := by rw [← hY g (hc _ _ hg).1,← hY g' (hc _ _ hg').1,
    (Prod.mk.inj (Prod.mk.inj hEq).2).1]
  have et : t = t' := by rw [← hY t (hc _ _ ht).1,← hY t' (hc _ _ ht').1,
    (Prod.mk.inj (Prod.mk.inj hEq).2).2]
  cases ef
  cases eg
  cases et
  rfl

#print axioms prim_triple
#print axioms triple_count
end PaperThree.Lattice
end
