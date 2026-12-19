module

public import OddTwin.Track3.VerifiedTrack3

/-! Exact finite CRT variance algebra for a fixed parameter. All event
moments are explicit; there is no randomness or cancellation in h. -/

@[expose] public section

open Finset
open scoped BigOperators
namespace OddTwin.KloostermanMobiusCorrelation
noncomputable section

variable {X : Type*}

/-- The uniform finite expectation; specialize X to a fixed monic box. -/
def crtFiniteMean (X : Type*) [Fintype X] : (X → ℝ) →ₗ[ℝ] ℝ where
  toFun f := (∑ x : X, f x) / (Fintype.card X : ℝ)
  map_add' f g := by simp [sum_add_distrib, add_div]
  map_smul' c f := by simp [smul_eq_mul, ← mul_sum, mul_div_assoc]

theorem crtFiniteMean_indicator [Fintype X] [DecidableEq X] (s : Finset X) :
    crtFiniteMean X (fun x => if x ∈ s then (1 : ℝ) else 0) =
      (s.card : ℝ) / (Fintype.card X : ℝ) := by
  change (∑ x : X, if x ∈ s then (1 : ℝ) else 0) / _ = _
  simp

def crtCentered (f : X → ℝ) (p : ℝ) : X → ℝ := f - p • (1 : X → ℝ)

/-- Algebraic unweighted expectation, not an assumption about a shift. -/
theorem crtKernel_diag (E : (X → ℝ) →ₗ[ℝ] ℝ) (f g : X → ℝ) (a b : ℝ)
    (hE : E 1 = 1) (hf : E f = a) (hg : E g = b) (hfg : E (f*g) = a*b)
    (hf2 : f*f = f) (hg2 : g*g = g) :
    E ((crtCentered f a * crtCentered g b)^2) =
      a*(1-a)*b*(1-b) := by
  have hh : (crtCentered f a * crtCentered g b)^2 =
      ((1-2*a)*(1-2*b)) • (f*g) +
      ((1-2*a)*b^2) • f + (a^2*(1-2*b)) • g +
      (a^2*b^2) • 1 := by
    ext x
    have hx := congrFun hf2 x
    have hy := congrFun hg2 x
    simp only [crtCentered, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply,
      Pi.smul_apply, Pi.one_apply, smul_eq_mul, Pi.add_apply] at *
    calc
      ((f x-a*1)*(g x-b*1))^2 =
          (f x*f x-2*a*f x+a^2)*(g x*g x-2*b*g x+b^2) := by ring
      _ = _ := by rw [hx,hy]; ring
  rw [hh]
  simp only [map_add, map_smul, smul_eq_mul, hE, hf, hg, hfg]
  ring

/-- Exactly one shared prime: the unshared centered factors make
the overlap term zero once the three-residue counts are known. -/
theorem crtKernel_shared (E : (X → ℝ) →ₗ[ℝ] ℝ)
    (f g h : X → ℝ) (a b c : ℝ)
    (hE : E 1 = 1) (hf : E f = a) (hg : E g = b) (hh : E h = c)
    (hfg : E (f*g) = a*b) (hfh : E (f*h) = a*c) (hgh : E (g*h) = b*c)
    (hfgh : E (f*g*h) = a*b*c) (hf2 : f*f = f) :
    E ((crtCentered f a * crtCentered g b) *
      (crtCentered f a * crtCentered h c)) = 0 := by
  have he : (crtCentered f a * crtCentered g b) *
      (crtCentered f a * crtCentered h c) =
      (1-2*a) • (f*g*h) -
      ((1-2*a)*c) • (f*g) - ((1-2*a)*b) • (f*h) +
      ((1-2*a)*b*c) • f +
      a^2 • (g*h) - (a^2*c) • g - (a^2*b) • h + (a^2*b*c) • 1 := by
    ext x
    have hx := congrFun hf2 x
    simp only [crtCentered, Pi.mul_apply, Pi.sub_apply, Pi.smul_apply,
      Pi.one_apply, Pi.add_apply, smul_eq_mul] at *
    calc
      (f x-a*1)*(g x-b*1)*((f x-a*1)*(h x-c*1)) =
          (f x*f x-2*a*f x+a^2)*(g x-b)*(h x-c) := by ring
      _ = _ := by rw [hx]; ring
  rw [he]
  simp only [map_add, map_sub, map_smul, smul_eq_mul, hE, hf, hg, hh, hfg, hfh, hgh, hfgh]
  ring

/-- Four different primes: all lower moments factor, but the
fourfold hit count is retained exactly, not treated as complete. -/
theorem crtKernel_disjoint (E : (X → ℝ) →ₗ[ℝ] ℝ)
    (f g h k : X → ℝ) (a b c d : ℝ)
    (hE : E 1 = 1) (hf : E f = a) (hg : E g = b) (hh : E h = c) (hk : E k = d)
    (hfg : E (f*g) = a*b) (hfh : E (f*h) = a*c) (hfk : E (f*k) = a*d)
    (hgh : E (g*h) = b*c) (hgk : E (g*k) = b*d) (hhk : E (h*k) = c*d)
    (hfgh : E (f*g*h) = a*b*c) (hfgk : E (f*g*k) = a*b*d)
    (hfhk : E (f*h*k) = a*c*d) (hghk : E (g*h*k) = b*c*d) :
    E ((crtCentered f a * crtCentered g b) *
      (crtCentered h c * crtCentered k d)) = E (f*g*h*k) - a*b*c*d := by
  have he : (crtCentered f a * crtCentered g b) *
      (crtCentered h c * crtCentered k d) =
      f*g*h*k - d • (f*g*h) - c • (f*g*k) - b • (f*h*k) - a • (g*h*k) +
      (c*d) • (f*g) + (b*d) • (f*h) + (b*c) • (f*k) +
      (a*d) • (g*h) + (a*c) • (g*k) + (a*b) • (h*k) -
      (b*c*d) • f - (a*c*d) • g - (a*b*d) • h - (a*b*c) • k +
      (a*b*c*d) • 1 := by
    ext x
    simp only [crtCentered, Pi.mul_apply, Pi.sub_apply, Pi.smul_apply,
      Pi.one_apply, Pi.add_apply, smul_eq_mul]
    ring
  rw [he]
  simp only [map_add, map_sub, map_smul, smul_eq_mul, hE, hf, hg, hh, hk,
    hfg, hfh, hfk, hgh, hgk, hhk, hfgh, hfgk, hfhk, hghk]
  ring

/-- The overlong four-prime class after inserting its actual zero hit count. -/
theorem crtKernel_disjoint_noHit (E : (X → ℝ) →ₗ[ℝ] ℝ)
    (f g h k : X → ℝ) (a b c d : ℝ)
    (hE : E 1 = 1) (hf : E f = a) (hg : E g = b) (hh : E h = c) (hk : E k = d)
    (hfg : E (f*g) = a*b) (hfh : E (f*h) = a*c) (hfk : E (f*k) = a*d)
    (hgh : E (g*h) = b*c) (hgk : E (g*k) = b*d) (hhk : E (h*k) = c*d)
    (hfgh : E (f*g*h) = a*b*c) (hfgk : E (f*g*k) = a*b*d)
    (hfhk : E (f*h*k) = a*c*d) (hghk : E (g*h*k) = b*c*d)
    (hfour : E (f*g*h*k) = 0) :
    E ((crtCentered f a * crtCentered g b) *
      (crtCentered h c * crtCentered k d)) = - (a*b*(c*d)) := by
  rw [crtKernel_disjoint E f g h k a b c d hE hf hg hh hk hfg hfh hfk hgh hgk hhk
    hfgh hfgk hfhk hghk, hfour, zero_sub]
  ring

/-- Weighted ledger: zero functions are not inferred for disjoint labels;
their explicitly negative covariance is retained under arbitrary signs. -/
theorem crtWeighted_variance {I : Type*} [Fintype I] [DecidableEq I]
    (E : (X → ℝ) →ₗ[ℝ] ℝ) (K : I → X → ℝ)
    (w d t : I → ℝ) (coprime : I → I → Prop)
    [DecidableRel coprime]
    (hn : ∀ i, ¬ coprime i i)
    (hdiag : ∀ i, E (K i * K i) = d i)
    (hcop : ∀ i j, coprime i j → E (K i * K j) = -(t i * t j))
    (hshare : ∀ i j, i ≠ j → ¬ coprime i j → E (K i * K j) = 0) :
    E ((∑ i, w i • K i)^2) =
      (∑ i, (w i)^2*d i) -
        ∑ i, ∑ j, if coprime i j then w i*w j*(t i*t j) else 0 := by
  have hentry (i j : I) : w i*w j*E (K i*K j) =
      (if i = j then (w i)^2*d i else 0) -
      (if coprime i j then w i*w j*(t i*t j) else 0) := by
    by_cases hij : i = j
    · subst j
      simp [hdiag, hn, pow_two]
    · by_cases hic : coprime i j
      · simp [hij, hic, hcop i j hic]
      · simp [hij, hic, hshare i j hij hic]
  simp_rw [pow_two, sum_mul, mul_sum, map_sum, smul_mul_assoc, mul_smul_comm,
    map_smul, smul_eq_mul]
  simp_rw [← mul_assoc, hentry, sum_sub_distrib]
  simp [pow_two, mul_assoc]

end
#print axioms crtFiniteMean_indicator
#print axioms crtKernel_diag
#print axioms crtKernel_shared
#print axioms crtKernel_disjoint
#print axioms crtKernel_disjoint_noHit
#print axioms crtWeighted_variance
end OddTwin.KloostermanMobiusCorrelation
