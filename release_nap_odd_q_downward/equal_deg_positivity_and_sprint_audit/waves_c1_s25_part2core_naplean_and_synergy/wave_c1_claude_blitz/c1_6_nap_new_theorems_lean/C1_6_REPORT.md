# Wave C1-6 Report: `NapNewTheorems` Lean 4.36.0 Formalization (Waves S20, S22, S24)

- **Author:** `nap`
- **Verdict:** **`LEAN_VERIFIED_REPO_READY`** (independently verified in Wave S25-3)
- **Toolchain:** `leanprover/lean4:v4.36.0` + Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`autoImplicit = false`, `relaxedAutoImplicit = false`)
- **Build Result:** `lake build --wfail` → exit `0`, **`0` errors, `0` warnings** (`6886` jobs)
- **Library Size:** `7` Lean source files (`NapNewTheorems.lean` + `6` submodules), **`2,336` lines**, **`112,125` bytes** (plus `AxiomsDump.lean`, `50` lines, `2,212` bytes)
- **Axiom Purity:** **`157 / 157`** public declarations (`134` theorems, `23` definitions) verified via both `AxiomsDump.lean` (`#nap_print_axioms_all`, written to `AXIOMS_LOG.txt`) and independent Lean `env.constants` inspection; axioms strictly `⊆ {propext, Classical.choice, Quot.sound}` (**`0`** custom axioms, **`0`** offenders, **`0`** forbidden code tokens, **`0`** RH/GRH imports)
- **Academic Framing:** Classic RH and Dirichlet GRH over $\mathbb{Z}$ are established (Alpöge, Nov 2026, Lean FRO verified; journal peer review pending). `NapNewTheorems` is fully elementary and imports no RH/GRH results.

---

## 1. Module Architecture & Exact Metrics

The submodule imports follow a linear chain on purpose so `lake build` elaborates one Mathlib-heavy module at a time on low-memory hosts.

| File | Lines | Bytes | Key Public Declarations & Role |
|---|---:|---:|---|
| `NapNewTheorems.lean` | `30` | `1,690` | Root aggregator importing all 6 submodules |
| `NapNewTheorems/FrobeniusFibre.lean` | `240` | `10,340` | `pFreePart`, `derivative_pow_add_char`, `derivative_derivative_pow_add_char`, `derivative_pFreePart`, `derivative_eq_iff_exists_add_pow`, `existsUnique_add_pow_of_derivative_eq`, `existsUnique_pow_add_pFreePart`, `add_mul_pow_char`, `pow_dvd_add_mul_pow_sub_pow`, `dvd_add_mul_pow_sub_pow` |
| `NapNewTheorems/S20QVdC.lean` | `246` | `13,121` | `frobenius_inverse_reduction`, `vdc_cauchy_schwarz`, `sum_norm_sq_sum_shift`, `vdc_cauchy_schwarz_correlation`, `polyBox`, `card_polyBox`, `add_mul_mem_polyBox`, `qvdc_step`, `qvdc_step_frobenius` |
| `NapNewTheorems/S22QuotientL1.lean` | `532` | `26,465` | `mean`, `meanSq`, `variance`, `fourierCoeff`, `parseval`, `fourierCoeff_eq_zero_of_invariant`, `card_annihilator`, `sum_norm_fourierCoeff_le`, `sum_norm_fourierCoeff_le_of_sum_eq_zero`, `sum_norm_fourierCoeff_le_sqrt_index_mul_variance`, `sum_norm_fourierCoeff_le_of_pow_invariant`, `sqrt_quotient_bound_lt`, `UL_quotient_bound` |
| `NapNewTheorems/S22Cartier.lean` | `157` | `6,703` | `pSection`, `X_pow_dvd_pSection_iff`, `coeff_pow_char_powerSeries`, `pSection_pow_mul`, `X_pow_dvd_pSection_pow_mul_iff`, `cartier_digits_vanish_iff`, `cartier`, `cartier_pow_mul` |
| `NapNewTheorems/S24FrobeniusSplitting.lean` | `650` | `32,149` | `collisionPoly`, `dvd_collisionPoly_iff`, `collisionPoly_pow_add_char`, `collisionPoly_pFreePart`, `natDegree_collisionPoly_le_report`, `card_irreducible_dvd_collisionPoly_le_seven`, `properHitSet`, `degenerateSet`, `hitSet`, `card_proper_hits_le`, `ncard_properHitSet_le_rpow`, `ncard_hitSet_le`, `ncard_hitSet_one_X_le`, `dvd_derivative_add_pow_mod_sub_derivative`, `QB`, `no_sqf_sqf_overlap_mod` |
| `NapNewTheorems/S22ULConcrete.lean` | `481` | `21,657` | `TruncRing`, `truncMk_trunc`, `tcoeff`, `coeffVec`, `UL`, `card_UL`, `truncRing_pow_char_eq_one_iff`, `UL_pow_char_eq_one_iff`, `cartierZeroSet`, `mul_pow_mem_cartierZeroSet_iff`, `card_cartierZeroSet`, `natCard_UL_torsion`, `natCard_UL_pow_range`, `UL_cartier_fourier_l1_bound` |
| **Total (lib)** | **`2,336`** | **`112,125`** | `157` public declarations (`134` theorems, `23` definitions); helper `AxiomsDump.lean`: `50` lines |

---

## 2. Exact Verified Results & Honest `[T]` vs `[T*]` Boundaries

All `157` declarations are unconditionally proved **`[T]`** in Lean 4.36.0. Relative to the source reports (`S24_1_REPORT.md`, `S22_1_REPORT.md`, `S20_ALIEN_MECHANISMS_REPORT.md`), the exact boundaries are:

1. **Wave S24-1 Frobenius-Splitting Collision Bound (`S24FrobeniusSplitting.lean`):**
   - **Proved `[T]`:**
     - `collisionPoly_pow_add_char`: `F_{B₀^p + H}(M₁, M₂) = F_H(M₁, M₂)` (independence of `B₀` in any characteristic `p`).
     - `natDegree_collisionPoly_le_report`: for `deg M_i ≤ 2b - d - 2` and `deg H ≤ b`, `deg F_H ≤ 8b - 3d - 2` (in fact `≤ 8b - 3d - 10`).
     - `card_irreducible_dvd_collisionPoly_le_seven`: for `b ≥ 1`, `deg H ≤ b`, `deg M_i < 2b`, and **`F_H(M₁, M₂) ≠ 0`**, at most `7` distinct monic irreducibles of degree `b` divide `F_H`.
     - `card_proper_hits_le` / `ncard_properHitSet_le_rpow`: `|properHitSet| ≤ 7 q^{b - ⌈b/p⌉} ≤ 7 q^{(1 - 1/p) b}` over any finite field `F` of char `p` (`deg M_i < 2b`).
     - `ncard_hitSet_le`: **`N_hit(M₁, M₂) ≤ 7 q^{b - ⌈b/p⌉} + (degenerateSet b M₁ M₂).ncard`**, explicitly isolating the degenerate fibres `F_B(M₁, M₂) = 0` (e.g., `M₁ = M₂`, or the char-3 spike `B'' = 0`, `M_i' = 0` audited in `S24_1_REPORT.md` §4.3).
     - `ncard_hitSet_one_X_le`: unconditional instance for `(M₁, M₂) = (1, X)` (`degenerateSet = ∅` over any perfect field).
     - Exact derivative invariance `(α + z^p mod B²)' ≡ α' (mod B)` and zero squarefree-squarefree overlap `no_sqf_sqf_overlap_mod` (holds for any `p ≠ 0` and any squarefree `B`).
   - **Not formalized (`[T*]` / separate):** The Kloosterman-square `Adm_{B²}` duality identity `K_b(M₁, M₂)` itself, the derivation of `B ∣ F_B` from `Car_fin((ε Z₁ - Z₂)/B²) = 0`, and any upper bound on `degenerateSet` for general `(M₁, M₂)` (e.g., `# {B : B'' = 0} ~ q^{2b/p}`).

2. **Wave S22-1 `U_L^p` Quotient Bound (`S22QuotientL1.lean`, `S22Cartier.lean`, `S22ULConcrete.lean`):**
   - **Proved `[T]`:** Fully hypothesis-free `UL_cartier_fourier_l1_bound` over **any** finite field `F` of char `p` (including `p = 2` and proper prime powers `q = p^r`), `k ≥ 1`, `L = p (k - 1) + 1 = p k - p + 1`, with concrete `U_L = (1 + s F⟦s⟧)/(s^{L+1})` (every class polynomial-represented via `truncMk_trunc`), `|U_L| = q^L`, `|U_L^p| = q^{k-1}`, `|U_L[p]| = q^{L+1-k}`, `U_L^p`-invariance of `Z_k = {u ∈ U_L : ∀ n < k, u_{p n + 1} = 0}`, `|Z_k| = q^{L-k}`, and
     $$\sum_{\eta \in \widehat{U_L}} |\widehat{f_k}(\eta)| \le \sqrt{q^{L - k + 1}(q^k - 1)} < q^{(L + 1) / 2}.$$
     `S22QuotientL1` also proves the slightly sharper zero-mean constant `q^{L+1-k} - 1` (`sum_norm_fourierCoeff_le_of_pow_invariant_of_sum_eq_zero`).
   - **Not formalized:** Combining `UL_cartier_fourier_l1_bound` with `eq:odd-pattern` / Hayes Weil bound to deduce the `G_{B²}` variance `q^{-d} + q^{pk - p + 2 - d + o(N)}`, the exact value `‖f̂_{i_min}‖₁ = ((p-1)/p) q^{(L+1)/2}`, and Weapons 1–4.

3. **Wave S20 Theorem 1 Algebraic Core (`FrobeniusFibre.lean`, `S20QVdC.lean`):**
   - **Proved `[T]`:** Unique decomposition `F = I(H) + G^p` (`existsUnique_add_pow_of_derivative_eq`), `frobenius_inverse_reduction` (`χ(I + G^p) = χ(r + G)` for odd prime `p`, abstract multiplicative `H`-periodic `{0, ±1}`-valued `χ`, given `H ∣ r^p - I`), exact subgroup `q`-van der Corput Cauchy–Schwarz (`vdc_cauchy_schwarz`, `vdc_cauchy_schwarz_correlation`), and polynomial-box instantiation (`qvdc_step`, `qvdc_step_frobenius` over any finite field `F`).
   - **Not formalized:** Stickelberger–Pellet (`μ(F) = ± χ_{F'}(F)`), existence of the CRT root `r_H`, iterating `s` steps through `H_1, ..., H_s`, Pólya–Vinogradov expansion of `1_{V_m}`, the **1D Weil bound**, off-diagonal square-degeneracy counting, and the resulting power-saving theorem statement.

---

## 3. Cleanliness & Exact Rebuild Commands

All files are UTF-8 without BOM, LF line endings with trailing newline, and Zero-PII (`scripts/audit_axioms_and_grep.py` exits `0` with `PASS`). The temporary `lean_nap_new_theorems/.lake/` directory (including the `.lake/packages` junction, safely unlinked first) was removed after verification, leaving a clean repo-ready source tree with `AxiomsDump.lean`, `AXIOMS_LOG.txt`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `.gitignore`, and `scripts/`.

```sh
cd lean_nap_new_theorems
lake build --wfail
lake env lean AxiomsDump.lean
# Or from c1_6_nap_new_theorems_lean/:
py -3 -B scripts/audit_axioms_and_grep.py
```
