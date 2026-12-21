import NapNewTheorems.FrobeniusFibre
import NapNewTheorems.S24FrobeniusSplitting
import NapNewTheorems.S22QuotientL1
import NapNewTheorems.S22Cartier
import NapNewTheorems.S22ULConcrete
import NapNewTheorems.S20QVdC

/-!
# NapNewTheorems root module (Author: nap)

Standalone Lean 4.36.0 + Mathlib `fc4f59e5` formalization of the reusable theorems of
Waves S20, S22 and S24 of the `fq_odd_sprint` track:

* `NapNewTheorems.FrobeniusFibre`: characteristic-`p` derivative lemmas shared by S20 and S24
  (`(B₀ ^ p + H)' = H'`, `(B₀ ^ p + H)'' = H''`, Frobenius fibres are the level sets of the
  derivative, the exact shift identity `(G + k * H₁) ^ p = G ^ p + k ^ p * H₁ ^ p`).
* `NapNewTheorems.S24FrobeniusSplitting`: Wave S24-1 Frobenius-splitting collision bound
  `N_hit(M₁, M₂) ≤ 7 q ^ ((1 - 1 / p) b)`, exact derivative invariance
  `(α + z ^ p)' ≡ α' (mod B)` and zero squarefree-squarefree overlap.
* `NapNewTheorems.S22QuotientL1`: Wave S22-1 abstract Parseval + Cauchy–Schwarz quotient
  theorem `∑_χ |f̂(χ)| ≤ √(|G / H| · Var f)` and the `U_L^p` quotient bound.
* `NapNewTheorems.S22Cartier`: exact characteristic-`p` Cartier invariance
  `S_r(h ^ p * g) = h^{(p)} * S_r(g)`.
* `NapNewTheorems.S22ULConcrete`: the concrete instantiation on
  `U_L = (1 + s F_q[s]) / (s^{L+1})`, `L = p k - p + 1`: `|U_L| = q^L`, `|U_L^p| = q^{k-1}`,
  `U_L^p`-invariance of the top-`k` Cartier-vanishing set and the hypothesis-free bound
  `∑_η |f̂_k(η)| ≤ √(q^{L-k+1} (q^k - 1)) < q^{(L+1)/2}`.
* `NapNewTheorems.S20QVdC`: Wave S20 Theorem 1 algebraic core (the `Frob_p⁻¹` reduction and the
  exact subgroup `q`-van der Corput Cauchy–Schwarz step).
-/
