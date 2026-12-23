import ClosedScale
import Conjectures.Goldbach.DswLeastPrimeSignedBand.Setup

/- The surjectivity conclusion is over primitive x. The second moment
   uses the normalization printed in Lemma 3.2. The selection weight
   is a normalized sample of disjoint prime slots with its residual
   monic factor. The projection estimates are independent of this bound. -/
open OddCarrier OddGoldbach OddGoldbach.Critical OddGoldbach.Windows Polynomial Finset
open OddTwin.Char3SingleRowEngine OddTwin.Char3SingleRowAndReflection
open PaperThree.Syzygy (events Event)
open Filter
open scoped Classical
noncomputable section
namespace PaperThree.Lattice
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000

def PrimitiveConclusion {p : ℕ} [ctx : OddCarrier.Data p]
    (h3 : 𝓹 = 3) (c C α θ ξ : ℝ) (h : ℕ) : Prop :=
  ∃ m : ℕ, ∀ᶠ n : ℕ in atTop, ∀ B u v : Poly, ∀ U V : Fin 𝓹 → Poly,
  ∀ d j e : ℕ, c*n ≤ d → ((B.natDegree+d:ℕ):ℝ) ≤ C*n →
  α*n ≤ j → (j:ℝ) ≤ 2*α*n → (e:ℝ) ≤ ξ*n →
  B.Monic → Squarefree B → dual B u v → Matched B u v U V → paired B U V →
  Balanced B u e → Balanced B v e →
  let z := d/3+j
  let w := d-z
  let a := (d-h)/3
  (∀ T : Finset (Fin 𝓹 → Poly),
    (∀ x ∈ T, primitiveCoordinates x ∧ monicAt (B.natDegree+w) (synth U x) ∧
      ¬hits V x (B.natDegree+(z-h)) a) →
    T.card * 𝓺^j ≤ 𝓺^(w+2*e+h+8)) ∧
  (∀ x : Tri, monicAt (B.natDegree+w) (synthT h3 U x) →
    ∃! y : TripleBox 𝓚 (length w e), tripleVal y = x) ∧
  (∀ x : Tri, monicAt (B.natDegree+z) (synthT h3 V x) →
    ∃! y : TripleBox 𝓚 (length z e), tripleVal y = x) ∧
  (∀ x y : Tri, cartier (polar B * (synthT h3 U x * synthT h3 V y)) = 0 ↔ dot3 x y = 0) ∧
  ∃ t : ℕ, Fit m t (B.natDegree+z) ∧ (cap m t:ℝ) ≤ θ*n ∧
    (∑ Y ∈ monics (B.natDegree+z), rightWeight m t (B.natDegree+z) Y) =
       (𝓺:ℝ)^(B.natDegree+z) ∧
    (∀ Y : Poly, rightUnit B m t (B.natDegree+z) Y ≠ 0 →
      monicAt (B.natDegree+z) Y ∧ smoothAt (cap m t) Y ∧ IsCoprime Y B) ∧
    (∀ accept : Event 𝓚 (length w e) (length z e) → Prop,
      let Δ := fun y : TripleBox 𝓚 (length z e) =>
        let Y := synthT h3 V (tripleVal y)
        (if IsCoprime Y B then rightWeight m t (B.natDegree+z) Y else 0)-1
      |∑ x ∈ (events 𝓚 (length w e) (length z e)).filter accept, Δ x.2.1 * Δ x.2.2| /
        (𝓺:ℝ)^(w+2*z-a) ≤ ((𝓺:ℝ)^(2*j))⁻¹)

theorem primitive_conclusion {p : ℕ} [ctx : OddCarrier.Data p] (h3 : 𝓹 = 3)
    {c C α θ ξ : ℝ} (hC : 0 < C) (hθ : 0 < θ) (hα : 0 < α)
    (hξ : ξ < α) (hc : 60*α ≤ c) (h : ℕ) :
    PrimitiveConclusion h3 c C α θ ξ h := by
  obtain ⟨m,hm⟩ := schedule hC hθ hα hξ hc h
  refine ⟨m,?_⟩
  filter_upwards [hm] with n hn
  intro B u v U V d j e hd hd' hj hj' he hB hs ha hd₀ hp hu hv z w a
  let t := (B.natDegree+z)/blockSize m
  obtain ⟨hj₀,hlo,hhi,hhead,hprice,hfit,hcap⟩ := hn B.natDegree d j e hd hd' hj hj' he
  have hw : w+z=d := by unfold w z;omega
  have hzw : z ≤ w := by unfold w z;omega
  refine ⟨exceptional_digits h3 hB hs ha hd₀ hp hu rfl hw hzw (by unfold z;omega),
    fun x hx => box_left h3 hB hd₀ hp hu x hx,fun x hx => box_right h3 hB hd₀ hp hv x hx,
    kernel h3 hB hp,t,hfit,hcap,normalize_slots hfit,fun _ h => support hfit h,?_⟩
  intro accept
  have hm := printed_slots h3 (j:=j) (e:=e) (m:=m) (a:=a) rfl hw (by unfold a;omega)
    (by omega) hj₀ hlo hhi V hfit hprice accept
  simp only [formula] at hm
  exact hm

theorem lemma32_primitive (F : Type) [Field F] [Fintype F] {a : ℕ}
    (hq : Fintype.card F = 3^a) {c C α θ ξ : ℝ}
    (hC : 0 < C) (hθ : 0 < θ) (hα : 0 < α)
    (hξ : ξ < α) (hc : 60*α ≤ c) (h : ℕ) :
    let : CharP F 3 := charP_of_card_eq_prime_pow hq
    let : OddCarrier.Data 3 := DswLeastPrime.mkOddData3 F 3 (by decide)
    PrimitiveConclusion (ringChar.eq F 3) c C α θ ξ h := by
  let : CharP F 3 := charP_of_card_eq_prime_pow hq
  let : OddCarrier.Data 3 := DswLeastPrime.mkOddData3 F 3 (by decide)
  exact primitive_conclusion (ringChar.eq F 3) hC hθ hα hξ hc h

#print axioms primitive_conclusion
#print axioms lemma32_primitive
end PaperThree.Lattice
end
