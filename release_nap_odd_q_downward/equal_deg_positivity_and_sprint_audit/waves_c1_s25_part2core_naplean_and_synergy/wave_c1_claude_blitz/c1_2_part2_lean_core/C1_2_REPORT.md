# Wave C1-2 Report: `Part2Core` Lean 4.36.0 Formalization of Part II Core Lemmas

- **Author:** `nap`
- **Verdict:** **`LEAN_VERIFIED_REPO_READY`** (independently verified in Wave S25-3)
- **Toolchain:** `leanprover/lean4:v4.36.0` + Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`autoImplicit = false`, `relaxedAutoImplicit = false`)
- **Build Result:** `lake build --wfail` → exit `0`, **`0` errors, `0` warnings** (`4098` jobs)
- **Library Size:** `11` Lean source files (`Part2Core.lean` + `10` submodules), **`2,354` lines**, **`115,704` bytes** (plus `AxiomsAudit.lean`, `162` lines, `7,171` bytes)
- **Axiom Purity:** **`158 / 158`** public declarations (`143` theorems, `15` definitions) verified via both `#print axioms` (`AXIOMS_LOG.txt`, bit-for-bit reproduced) and direct Lean `env.constants` inspection; axioms strictly `⊆ {propext, Classical.choice, Quot.sound}` (**`0`** custom axioms, **`0`** offenders, **`0`** forbidden code tokens, **`0`** RH/GRH imports)
- **Python Probe Cross-Check:** `py -3 -B -I scripts/probe_c1_2_part2_core.py` → **`174,565 / 174,565`** checks, **`0`** violations, `l3810_max_ratio = 1/2` (`29.2s`–`30.2s`, reproduced bit-for-bit across all suites)
- **Literature Note:** Targets core algebraic and combinatorial lemmas from Part II of `hexagon:2612.01695v1` (an unreviewed preprint; strictly a `hexagon:` ID, not `arXiv:`). Every lemma was re-derived from first principles. Classic RH and Dirichlet GRH over $\mathbb{Z}$ are established (Alpöge, Nov 2026, Lean FRO verified; journal peer review pending); `Part2Core` is fully elementary and imports no RH/GRH results.

---

## 1. Module Architecture & Exact Metrics

| File | Lines | Bytes | Key Public Declarations & Role |
|---|---:|---:|---|
| `Part2Core.lean` | `29` | `1,368` | Root aggregator importing all 10 submodules |
| `Part2Core/Box.lean` | `124` | `4,366` | `toPoly`, `coeffVec`, `box K ℓ` (`V_ℓ = {f : deg f < ℓ}`), `card_box : #V_ℓ = \|K\|^ℓ` |
| `Part2Core/Wronskian.lean` | `162` | `7,242` | `wronsk B C = B C' - B' C`, `wronsk_twojets_second`, `wronsk_twojets_third`, `wronsk_row_expansion` (arbitrary unit `λ`), `row_relation_pencil`, `wronsk_add_mul_pow_char`, `wronsk_mul_pow_pred_char`, `derivative_shift_char` |
| `Part2Core/L3810.lean` | `428` | `21,521` | `jetPoly`, `card_jet_zeros_le` (`r = 1` if `π ∣ H X²`, else `2`), `card_jet_zeros_le_two_mul`, `card_jet_zeros_le_of_dvd`, `l3810_card_le`, `l3810_card_mul_pow_le`, `monic_shift` (`p * ℓ ≤ Δ`) |
| `Part2Core/L6674.lean` | `158` | `8,631` | `mass`, `card_le_three`, `no_mark_of_odd`, `odd_pattern_test_eq_zero`, `signed_strip_test_eq_neg_unsigned`, `dkill_spec`, `odd_pattern_test_eq_zero_dkill`, `odd_pattern_test_eq_zero_of_safe`, `odd_pattern_test_eq_zero_paper` |
| `Part2Core/CartierTheta.lean` | `247` | `11,312` | Wilson `(p-1)! = -1` (`factorial_pred_cast_char`), `iterate_derivative_char`, `dvd_iterate_derivative_pow_pred_mul_add`, `cartierLattice B c₀`, `exists_mem_cartierLattice_sub`, `mul_mem_cartierLattice_iff`, `sq_dvd_of_mem_cartierLattice` |
| `Part2Core/CartierDual.lean` | `266` | `13,758` | `cartier_decomposition`, `cartier_decomposition_char`, `dual_param_dvd`, `dvd_iterate_derivative_mul_pow_add`, `dvd_iterate_derivative_iff`, `pow_dvd_iterate_derivative_iff`, `pow_dvd_pairing`, `mem_cartierLattice_iff_pairing`, `mem_cartierLattice_iff_pairing'`, `mem_cartierLattice_iff_pairing_symm` |
| `Part2Core/CartierOp.lean` | `145` | `7,356` | `cartier p f`, `cartier_pow : Car(f)^p = -f^{(p-1)}`, `cartier_add`, `cartier_pow_mul`, `cartier_derivative`, `dvd_cartier_pairing`, `mem_cartierLattice_iff_dvd_cartier`, `cartier_dot` |
| `Part2Core/HankelBasic.lean` | `313` | `15,013` | `resPair`, `resPair_X_pow_mul`, `IsHankelKer`, `LeadingNondeg`, `hankel`, `hankel_mulVec_eq_zero_iff`, `leadingNondeg_iff_det_ne_zero`, `dvd_of_isHankelKer`, `natDegree_add_le_of_isHankelKer`, `le_rank_add_of_ker_le`, `rank_add_le_of_mulVec_eq_zero` |
| `Part2Core/HankelRec.lean` | `336` | `18,180` | `odd_rec_direct`, `odd_rec_rank_le`, `odd_rec_rank_eq`, `odd_rec_kernel`, `leadingNondeg_iff_minimal`, `exists_recurrence_of_rank_lt` |
| `Part2Core/HankelCount.lean` | `146` | `6,957` | `extendSeq`, `eq_of_recurrence`, `card_recurrent_le`, `card_hankel_rank_eq_le` (`≤ q^{2r+1}`) |
| **Total (lib)** | **`2,354`** | **`115,704`** | `158` public declarations (`143` theorems, `15` definitions); helper `AxiomsAudit.lean`: `162` lines |

---

## 2. Scope & Honest `[T]` vs `[T*]` Boundaries

All `158` declarations in `Part2Core` are unconditionally proved **`[T]`** in Lean 4.36.0 with zero hidden assumptions. Note the exact scope boundaries relative to `hexagon:2612.01695v1` Part II:

1. **`L3808-3812` Replacement Lemma (`Part2Core.L3810`):** Holds over **any** finite field `K` (including proper prime powers $\mathbb{F}_{p^r}$ and even $p = 2$), **any** unit `lam : Kˣ`, and **any** irreducible `π ∤ D * S * F` (not required to be monic). Note: `ChenPosV2/L3810Lemma.lean` (Wave S24-2) independently formalizes the same lemma; `Part2Core.L3810` additionally exposes the abstract `card_jet_zeros_le`, the sharp `r = 1` degenerate case (`π ∣ H` or `π ∣ X`), the probability form `l3810_card_mul_pow_le`, and `monic_shift` (`p * ℓ ≤ Δ`), without an unused `Odd p` hypothesis.
2. **Generalized `L6674` Deletion (`Part2Core.L6674`):** Formalizes the **combinatorial pattern-level soundness** (any linearly ordered field, arbitrary `coef`, closed interval `[a, b]` with `0 < a`, `1 - 2d < a`, `b ≤ 1/2`, `d > 1/4`). The analytic steps invoking `lem:row-tworows-half`, `Rule 3`, `th:row-tworows`, `th:odd-band`, `th:row-multiple`, and the $O(1/N)$ rounding error remain outside Lean (**`[T*]`** in downstream positivity theorems).
3. **Cartier Duality `lem:row-car-dual` (`Part2Core.CartierTheta`, `CartierDual`, `CartierOp`):**
   - `CartierTheta` and `CartierDual` work over **any** `CommRing R` of prime characteristic `p` (including `p = 2`) for `B` satisfying `IsCoprime B (derivative B)`.
   - `CartierOp` connects to the genuine Cartier operator `cartier p f` over **any** `[Field K] [CharP K p] [PerfectRing K p]` (covering all finite fields $\mathbb{F}_{p^r}$).
   - **Not formalized:** Existence of dual **monic bases** `U_0, ..., U_{p-1}` and `V_0, ..., V_{p-1}` of `L(c₀)` and `L(c₀*)` and the degree law $\sum \deg U_i = pb + \binom{p}{2}$ (numerically verified for prime fields `F_3, F_5` in `probe_c1_2_part2_core.py`, Suite `C5`: `66/66` checks, `0` violations). `cartier_dot` proves the dot formula *given* dual families `U, V`.
   - **Not formalized:** An explicit `Fintype.card` quotient isomorphism `#(L(c₀)/B²R) = q^b`; the algebraic characterization is given by `exists_mem_cartierLattice_sub` + `mul_mem_cartierLattice_iff`.
4. **Hankel Rank Recursion `lem:odd-rec` (`Part2Core.HankelBasic`, `HankelRec`, `HankelCount`):** Works over **any** field `k` (arbitrary characteristic). `odd_rec_rank_eq` weakens the paper's `e + t₁ < min l₁ l₂` to `e + t₁ ≤ min l₁ l₂`; `odd_rec_kernel` requires only `e + t₁ ≤ l₁` (and holds trivially even at `l₂ = 0`). `card_hankel_rank_eq_le` sharpens `q^{2r + O(log N)}` to `q^{2r + 1}`. **Not formalized:** Importing `LaurentSeries k` to prove the textbook equivalence between `LeadingNondeg a e` (`det H^{e,e} ≠ 0`) and `gcd(P, Q) = 1` for a rational function `P / Q` (checked numerically in `probe_c1_2_part2_core.py`, Suite `H_R`: `1,809/1,809` checks, `0` violations).
5. **Part II analytic core not in `Part2Core`:** `prop:row-car-marginal`, `th:row-multiple`, `th:odd-band`, `prop:row-res-edge`, `th:row-tworows`, `lem:row-tworows-half`, and function-field RH / Weil 1948 remain outside this library.

---

## 3. Probe Summary (`scripts/probe_c1_2_part2_core.py`)

| Suite Group | Checks | Violations | Scope |
|---|---:|---:|---|
| `C1_*` | `2,100` | `0` | `f^{(p)} = 0`, `Car(f)^p = -f^{(p-1)}`, `Car(f') = 0`, top Leibniz/Wilson, `p`-linearity (`F_2..F_25`) |
| `C2_*` | `769` | `0` | `L(c₀)` lifts, index `q^b`, `G² ∣ X` |
| `C3_*` | `21,389` | `0` | Exact decomposition, residue formula, integrality, exhaustive duality (`F_2..F_25`) |
| `C5_*` | `66` | `0` | Dual monic bases & degree law (prime fields `F_3, F_5`; not Lean-formalized) |
| `H_A..H_D, H_K` | `141,620` | `0` | Exhaustive `lem:odd-rec` direct/bound/equality/kernel (`F_2, F_3, F_5`) |
| `H_D2, H_N, H_R` | `3,997` | `0` | Kernel under `e + t₁ ≤ l₁`, entropy `≤ q^{2r+1}`, Kronecker `gcd(P, Q) = 1` |
| `L_*` | `1,829` | `0` | Exhaustive `L3810` counts (`max ratio = 1/2`) & `monic_shift` (`F_2..F_25`) |
| `P_*` | `986` | `0` | `L6674` pattern soundness, S23-3 parameters, paper instance |
| `W_*` | `1,800` | `0` | `L3800` expansion, row pencil, translation, `W(B R^{p-1}, C)`, two-jets |
| **Total** | **`174,565`** | **`0`** | Pure Python 3 stdlib, deterministic seeds, exact arithmetic |

---

## 4. Cleanliness & Exact Rebuild Commands

All files are UTF-8 without BOM, LF line endings with trailing newline (`results/probe_c1_2_stdout.txt` normalized from CRLF to LF during S25-3), and Zero-PII. The temporary `lean_part2_core/.lake/` directory (including the `.lake/packages` junction, safely unlinked first) was removed after verification, leaving a clean repo-ready source tree with `AxiomsAudit.lean`, `AXIOMS_LOG.txt`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `.gitignore`, `scripts/`, and `results/`.

```sh
cd lean_part2_core
lake build --wfail
lake env lean AxiomsAudit.lean
# From c1_2_part2_lean_core/:
py -3 -B -I scripts/gen_axioms_audit.py hygiene lean_part2_core
py -3 -B -I scripts/probe_c1_2_part2_core.py
```
