import ClosedCenters

open OddTwin.Char3SingleRowEngine OddTwin.Char3SingleRowAndReflection
open PaperThree.Syzygy (events Event)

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

/-- The two printed conclusions on the actual prime selection, together
    with the stronger integrated estimate for arbitrary primitive rows. -/
def Selection (h3 : 𝓹 = 3) (B M : Poly) (w z j h m l t r : ℕ) : Prop :=
  Fit m l (B.natDegree+w) ∧ Fit m t (B.natDegree+z) ∧
  (∑ Y ∈ monics (B.natDegree+z), rightWeight m t (B.natDegree+z) Y) =
    (𝓺:ℝ)^(B.natDegree+z) ∧
  (∀ Y : Poly, rightUnit B m t (B.natDegree+z) Y ≠ 0 →
    monicAt (B.natDegree+z) Y ∧ smoothAt (cap m t) Y ∧ IsCoprime Y B) ∧
  (∀ X ∈ leftPool B m l (B.natDegree+w), monicAt (B.natDegree+w) X ∧
    smoothAt (cap m l) X ∧ Squarefree X ∧ IsCoprime B X ∧ IsCoprime M X) ∧
  (∀ u v : Poly, dual B u v → ∀ e ≤ slip r, Balanced B u e → Balanced B v e →
    ∀ U V, Matched B u v U V → paired B U V →
    (∀ T : Finset (Fin 𝓹 → Poly), (∀ x ∈ T,
        synth U x ∈ leftPool B m l (B.natDegree+w) ∧ ¬ExactFiber B v M U V x w z h) →
      T.card * 𝓺^j ≤ 𝓺^(w+2*e+(h+3*M.natDegree)+8)) ∧
    (∀ accept : Event 𝓚 (length w e) (length z e) → Prop,
      let Δ := fun y : TripleBox 𝓚 (length z e) =>
        let Y := synthT h3 V (tripleVal y)
        (if IsCoprime Y B then rightWeight m t (B.natDegree+z) Y else 0)-1
      |∑ x ∈ (events 𝓚 (length w e) (length z e)).filter accept, Δ x.2.1 * Δ x.2.2| /
        (𝓺:ℝ)^(w+2*z-(w+z-(h+3*M.natDegree))/3) ≤ ((𝓺:ℝ)^(2*j))⁻¹)) ∧
  (∃ D ∈ vectors B.natDegree, dual B 0 D) ∧
  ∀ D : Poly, dual B 0 D →
    (missed B D M z m t r).card * 𝓺^(1699*r) ≤ 𝓺^B.natDegree ∧
    ∀ K : Poly → Poly, ∀ S : Poly → Finset Poly, Family B D w r S →
      (∑ u ∈ regular B D r, ∑ f ∈ S u, Loss B (D-u) M (K u) z h m t f ^ 2) /
        (𝓺:ℝ)^(B.natDegree+2*z) ≤ ((𝓺:ℝ)^(j+16*r))⁻¹ ∧
      (∑ u ∈ regular B D r, ∑ f ∈ S u, |Loss B (D-u) M (K u) z h m t f|) *
        (𝓺:ℝ)^(7*r) ≤ (𝓺:ℝ)^(B.natDegree+w+freeLen w z h M.natDegree)

theorem selection_at (h3 : 𝓹 = 3) (A : Level B M w z h m l t r y d)
    (hj : z=(w+z)/3+j) (hl : 30*j ≤ w+z) (hh : w+z ≤ j^2)
    (hp : price m*m ≤ j) : Selection h3 B M w z j h m l t r := by
  refine ⟨A.left,A.right,normalize_slots A.right,fun _ hy => support A.right hy,?_,?_,
    dual_center A.base A.sqfree,fun _ hD => ⟨rare A hD,balanced_average h3 A hj hD⟩⟩
  · intro X hX
    obtain ⟨h₁,h₂,h₃,h₄⟩ := left_factors A.left A.modulus A.lower _ hX
    exact ⟨h₁,(sample_property A.left residual_primes (mem_filter.mp hX).1).2,h₂,h₃,h₄⟩
  intro u v ha e he hu _ U V hd hUV
  refine ⟨on_slots h3 A hj ha hd hUV hu he,?_⟩
  intro accept
  have hz := A.split.low
  rw [h3] at hz
  have h₀ := A.split.pos
  unfold slip at he
  have hw := printed_slots h3 (j:=j) (e:=e) (m:=m) (a:=(w+z-(h+3*M.natDegree))/3) hj
    rfl (by omega) (by omega) (by omega) hl hh V A.right hp accept
  simp only [formula] at hw
  exact hw

#print axioms selection_at
end PaperThree.Lattice
end
