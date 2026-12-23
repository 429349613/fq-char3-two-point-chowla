import ClosedCauchy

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

variable {e : ℕ}

def ExactFiber (B v M : Poly) (U V x : Fin 𝓹 → Poly) (w z h : ℕ) : Prop :=
  let a := (w+z-(h+3*M.natDegree))/3
  let s := z-(h+3*M.natDegree)
  hits V x (B.natDegree+s) a ∧
  ∀ K : Poly, monicAt (B.natDegree+w+(B.natDegree+z)) K → cartier (polar B*K) = 0 →
    (rightChoices B v M K z h (synth U x)).card = 𝓺^(s-a)

theorem exact_of_hits (h3 : 𝓹 = 3) (hb : B.Monic) (hs : Squarefree B)
    (ha : dual B u v) (hd : Matched B u v U V) (hp : paired B U V)
    (hu : Balanced B u e) (he : e+h+3*M.natDegree ≤ z)
    (hM : M.Monic) (hBM : IsCoprime B M) (x : Fin 𝓹 → Poly)
    (hf : monicAt (B.natDegree+w) (synth U x)) (hc : IsCoprime M (synth U x))
    (hex : hits V x (B.natDegree+(z-(h+3*M.natDegree))) ((w+z-(h+3*M.natDegree))/3)) :
    ExactFiber B v M U V x w z h := by
  let a := (w+z-(h+3*M.natDegree))/3
  let s := z-(h+3*M.natDegree)
  have hcv : Covers B v (synth U x) (B.natDegree+s) a := by
    intro t ht
    obtain ⟨y,hy,heq⟩ := hex t ht
    exact ⟨synth V y,synth_jet hd.rightJet y,hy,by rw [hp.dot,heq]⟩
  refine ⟨hex,?_⟩
  intro K hk hK
  unfold rightChoices
  rw [show z-h-𝓹*M.natDegree=s by rw [h3];unfold s;omega]
  exact right_class_size hb hs ha hu (by unfold s;omega) hBM hM.ne_zero hf.1 hc
    (synth_jet hd.left.congr x) (by rw [hf.2];exact hk) hK
    (by rw [natDegree_pow,h3];unfold s;omega)
    (by rw [hf.2,h3];unfold s;omega) hcv

theorem all_centers (h3 : 𝓹 = 3) (hb : B.Monic) (hs : Squarefree B)
    (ha : dual B u v) (hd : Matched B u v U V) (hp : paired B U V)
    (hu : Balanced B u e) (he : e+h+3*M.natDegree ≤ z)
    (hM : M.Monic) (hBM : IsCoprime B M) (hz : z=(w+z)/3+j) (hw : z ≤ w)
    (T : Finset (Fin 𝓹 → Poly))
    (ht : ∀ x ∈ T, primitiveCoordinates x ∧ monicAt (B.natDegree+w) (synth U x) ∧
      IsCoprime M (synth U x) ∧ ¬ExactFiber B v M U V x w z h) :
    T.card * 𝓺^j ≤ 𝓺^(w+2*e+(h+3*M.natDegree)+8) := by
  refine exceptional_digits h3 hb hs ha hd hp hu hz rfl hw (by omega) T ?_
  intro x hx
  obtain ⟨h₀,h₁,h₂,h₃⟩ := ht x hx
  exact ⟨h₀,h₁,fun hh => h₃ (exact_of_hits h3 hb hs ha hd hp hu he hM hBM x h₁ h₂ hh)⟩

theorem on_slots (h3 : 𝓹 = 3) (A : Level B M w z h m l t r y d)
    (hj : z=(w+z)/3+j) (ha : dual B u v) (hd : Matched B u v U V) (hp : paired B U V)
    (hu : Balanced B u e) (he : e ≤ slip r)
    (T : Finset (Fin 𝓹 → Poly)) (ht : ∀ x ∈ T,
      synth U x ∈ leftPool B m l (B.natDegree+w) ∧ ¬ExactFiber B v M U V x w z h) :
    T.card * 𝓺^j ≤ 𝓺^(w+2*e+(h+3*M.natDegree)+8) := by
  have ho := A.split.order (b:=B.natDegree)
  have h₀ := ho.1
  rw [h3] at h₀
  have hy := A.room.residue
  have hc : IsCoprime B M := rough_small A.rough A.modulus (by omega)
  refine all_centers h3 A.base A.sqfree ha hd hp hu (by omega) A.modulus hc hj ho.2.1 T ?_
  intro x hx
  obtain ⟨hf,hbad⟩ := ht x hx
  obtain ⟨hh,hs,_,hM⟩ := left_factors A.left A.modulus A.lower _ hf
  exact ⟨fun _ => primitive_of_squarefree U x hs,hh,hM,hbad⟩

#print axioms exact_of_hits
#print axioms all_centers
#print axioms on_slots
end PaperThree.Lattice
end
