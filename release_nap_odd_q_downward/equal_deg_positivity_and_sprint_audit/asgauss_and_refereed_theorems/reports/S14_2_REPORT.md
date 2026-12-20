# Wave S14-2: Theorem AS-Gauss Hostile Audit & Standalone Lean 4.36.0 Formalization

- **Author:** `nap`
- **Track:** `tracks/fq_odd_sprint/wave_s14/s14_2_as_gauss_lean4`
- **Source targets audited:** Idea 4 (`Theorem AS-Gauss`, `CREATIVE_SPARKS_R4.md`, lines 119–144) and Spark A (Round 5 companions, `CREATIVE_SPARKS_R5.md`, lines 33–70).
- **Epistemic tags:** `[T]` proved exact theorem (with Lean 4.36.0 status explicitly marked) · `[T*]` conditional on cited unreviewed work · `[N]` exact deterministic Python audit (`py -3 -B -I`, stdlib only) · `[X]` erratum, counterexample, missing hypothesis, or structural barrier.
- **Classification:** **`恒等变换` / 新代数工具** (`ALIVE_TOOL` — **not** `无条件突破` or `条件性突破` for closing `q = 5, 7` or the `134` open odd fields `< 719`).
- **2026 academic context:** Classic RH and Dirichlet GRH are proved (Alpöge, Nov 2026, Lean FRO verified; journal peer review pending). Nothing in this audit uses `Z`-RH/GRH. Zero `arXiv:` / `hexagon:` identifiers are conflated.
- **Protected directories:** the read-only reference Lean repository, external partial Mathlib checkout, and all KB files (`dead_ends.json`, `route_barriers.json`, `sync_taste_kb.py`, `taste_entries_extra.json`, `math_kb.sqlite`) strictly untouched.

---

## Executive Verdict

**Verdict: `ERRATUM_FOUND` (core theorem & algebraic machinery verified in Lean 4.36.0; one missing hypothesis erratum and several unstated edge-case restrictions flagged).**

1. **Core Theorem AS-Gauss & algebraic core (`[T]`, 100% Lean 4.36.0 verified):** Over **every** odd finite field `K` (`q = p^r`, prime `p ≠ 2`, both prime and proper prime powers) and **every** nontrivial additive character `ψ₀ : AddChar K ℂ`, `fChar ψ₀ x F = ψ₀ (Tr_F(x²))` is completely multiplicative on all monic `F`, satisfies the exact local-ring / non-squarefree factorization `asGauss_general` (including `p ∣ e_i` and `p ∣ c`), and yields `(-g)^{-c} ∑_{x ∈ V_c} f_x(C) = μ(C)` for all squarefree monic `C` (`asGauss_sqf`).
2. **Standalone Lean 4.36.0 library (`lean/`):** **25 `.lean` files (3,001 lines total, max 159 lines/file — all `≤ 160` lines)**, toolchain `leanprover/lean4:v4.36.0`, Mathlib rev `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, **0 errors, 0 warnings, 0 `sorry`, 0 `admit`, 0 custom `axiom`, 0 `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler`, 0 RH/GRH imports**. `lean/AXIOMS_LOG.txt` certifies **135/135** public theorems and lemmas depend solely on `{propext, Classical.choice, Quot.sound}` (`bad = 0`, `rc = 0`).
3. **Erratum #1 (`[X]`/`[T]`):** `CREATIVE_SPARKS_R4.md` line 129 claims `f_{x^p}(C) = f_x(C)` for an arbitrary nontrivial additive character `ψ₀` of `F_q`. This is **FALSE** over non-prime `F_q = F_{p^r}` (`r ≥ 2`) whenever `ψ_c(a) = ζ_p^{Tr(c a)}` has `c ∉ F_p` (`30/60` failures in `F_9`, `24/60` in `F_25`, `19/60` in `F_49`). The exact condition is **`Frob_p`-invariance of `ψ₀`** (`∀ a, ψ₀(a^p) = ψ₀(a)`, i.e. `c ∈ F_p^*`), under which `f_{x^p} = f_x` holds for **all** monic `C` (squarefree and non-squarefree). All three exact Frobenius laws (`fChar_frobenius_p`, `fChar_frobenius_twisted`, `fChar_frobenius_q`) are proved in Lean.
4. **End-state ceiling (`[X]`):** `AS-Gauss` remains an **`ALIVE_TOOL`**, **not** a standalone closure of `E(5^a) = E(7^a) = 0` or `134/134`. Its `L¹` norm is `q^{c/2}` (vs `L² = 1`), and constant rows `x ∈ F_q` force `‖U‖_{2→2} ≥ √q` (exceeding `√q` when `p ∣ c`).

---

## Errata, Missing Hypotheses & Edge-Case Audit

| # | Source Claim | Status | Exact Finding / Counterexample |
|---|---|---|---|
| **E1** | `CREATIVE_SPARKS_R4.md` L129: `f_{x^p}(C) = f_x(C)` for arbitrary nontrivial `ψ₀` on `F_q` | **`[X]` Erratum** (exact fix `[T]` in Lean) | Over `F_q = F_{p^r}` (`r ≥ 2`), `Tr_F((x^p)²) = (Tr_F(x²))^p`, so `f_{x^p, ψ_c}(F) = f_{x, ψ_{c^{q/p}}}(F)` (`fChar_frobenius_twisted`). Fails when `c ∉ F_p`: `F_9` `tw=(0,1)` **`30/60`** fail; `F_25` `tw=(0,1)` **`24/60`** fail; `F_49` `tw=(0,1)` **`19/60`** fail. Holds for **all** monic `F` (including non-sqf) when `c ∈ F_p^*` (`60/60` pass on `F_9, F_25, F_49` for `tw=(1,0),(2,0)`), and `f_{x^q}(F) = f_x(F)` holds unconditionally for all `ψ₀` (`60/60` across all 12 configs). |
| **E2** | `CREATIVE_SPARKS_R4.md` L127: non-squarefree behavior of `(-g)^{-c} ∑_{x∈V_c} f_x(C)` | `[T]` Sharp note | Does **not** vanish on non-sqf `C`; obeys `∏_i (-g)^{-e_i d_i} L(d_i, e_i)` with modulus `q^{e_i d_i / 2}` when `p ∣ e_i` and `q^{(e_i - 1) d_i / 2}` when `p ∤ e_i` (e.g., `F_49, π deg 2, e=7`: `49^{14-7} = 49^7 = 678,223,072,849`). Fully proved in `asGauss_general`. |
| **E3** | `CREATIVE_SPARKS_R4.md` L132: `(F, F+1)` Schur compression "whenever `det B ≠ 0`" | `[N]` Frequency caveat | `det B = 0` is **common**, not rare: `F_3, c=3` has `6/12` sqf pairs with `det B = 0` (`50%`); `F_9, c=3` has `72/134` (`53.7%`); `F_5, c=3` has `15/80` (`18.8%`); `F_5, c=4` has `15/67` (`22.4%`); `F_7, c=3` has `10/68` (`14.7%`). At `c = 2` (`w = 1`), `det B = 0` occurred `0` times (`F_9, F_25, F_49`). Also `twin_diag_isotropy` holds for all `deg P < deg F` (`c ≥ 1`), covering `w = ⌊(c+1)/2⌋` even at `c = 1`. |
| **E4** | `CREATIVE_SPARKS_R4.md` L133: `S2R-2` Schur compression at `h = 1` | `[X]` Missing hypotheses | Requires: (a) **constant `h ∈ F_q^*`** — at `F_5, n=6, c=4, h=T+1` (`deg h = 1`), isotropy fails **`39/39` (`100%`)**; (b) `deg M₁ = deg M₂`; (c) **`det H_w ≠ 0`** — happens frequently (`13/59` at `F_5 n=7,c=5`, `12/57` at `F_5 n=6,c=4,h=1`, `9/65` at `F_7 n=6,c=4,h=1`). Notably in char `p`, if `p ∣ deg M₁` and `M₁ = T^p + c₀` then `M₁' = 0` forces `det H_w = 0` (`43/43` in `F_9` initial slice); likewise `M₁ = T^3+T, M₂ = T^3+T+1` (`M₁' = M₂' = 1`) has `det H_w = 0`. A non-degenerate `F_9` pair `M₁ = T^3+T, M₂ = T^3+2T` gives `det H_w = 2 ≠ 0` (`w = 4`). |
| **E5** | `CREATIVE_SPARKS_R5.md` L40–41: Euler-trace isotropy sharpness at `x = T^{c/2}` | `[T]` Exact formula | For even `c ≥ 2`, `tr_C((T^{c/2})²) = -a_{c-1}` (not `1` in general — vanishes whenever `a_{c-1} = 0`). Verified in Lean (`eulerTr_sharp_even`) and in Python (e.g., `F_49`: `tr_{T^2+T}(T^2) = 6 = -1 mod 7`; the 40-poly slice `cs[:40]` in `s14_2_results.json` happened to have `a₁ = 0`, explaining `sharp_deg_w_nonzero = 0`). |
| **E6** | `CREATIVE_SPARKS_R5.md` L43: Jacobi duality `χ_q((-1)^{c(c-1)/2}) (A/C)` | `[N]` Notation & hypothesis | Spark A writes `χ_q` where Idea 4 writes `χ_2` (same quadratic character of `F_q^*`). Both `(A, C) = 1` and squarefree `C` are **strictly necessary** (nonzero counterexamples recorded in every tested field: `noncop = 2–8`, `nsqf = 1–9`). |
| **E7** | `CREATIVE_SPARKS_R5.md` L48–50: `G_c(C₁, C₂)` | `[T]`/`[N]` Collision note | `gcd` cancellation holds even for non-squarefree `D`. When `c = p`, **coprime squarefree** polynomials `T^p - T` and `T^p - T + 1` have **identical Hankel matrices** `H_{C₁} = H_{C₂}` and `G_p(C₁, C₂) = 1` (verified over `F_5` and `F_9`). |
| **E8** | `CREATIVE_SPARKS_R4.md` L130: `L(z, f_x)` degree `≤ 2 deg x - 1` when `p ∤ deg x` | `[N]` Exactness & twist note | When `p ∤ deg x` (so `deg x ≥ 1`), `deg L = 2 deg x - 1` (sharp). When `p ∣ deg x`, degree collapses (e.g. `x = T^p` gives `S_abs = [1, √q, 0, ...]`). At `F_9, x = T^3 + T^2`, non-`F_3` twist `tw=(0,1)` shifts `|S_{0..4}|` from `[1, 5.196, 9, 46.765, 81]` (`tw=(1,0)`) to `[1, 3, 0, 27, 81]`. |

*(Sign of `g` check: for canonical `ψ_1`, `F_9` gives `g = +3`, `F_25` gives `g = -5`, `F_49` gives `g = +7`, all matching `g² = χ₂(-1) q` with `χ₂(-1) = +1` for `q ≡ 1 mod 4` and `-1` for `q ≡ 3 mod 4`.)*

---

## Part 1 — Hostile From-Scratch Pure Python Audit (`[N]`)

- **Script:** `scripts/audit_s14_2_as_gauss.py` (pure Python 3 stdlib, deterministic, Zero-PII, `py -3 -B -I`, exit code `0`, `113.082 s`).
- **Results:** `results/s14_2_results.json`.

### 1.1 Gauss Sum & Quadratic Hasse–Davenport (`d = 2`)
Across `F_3, F_5, F_7, F_9, F_25, F_49` (canonical, non-square, and non-`F_p` twists; 15 character configs), overall `max_err = 3.81e-12` (`F_49` non-`F_p` twist float64 rounding).

### 1.2 Full `V_c` Enumeration of Theorem AS-Gauss, Multiplicativity & Frobenius Laws

| Field | Twist | `sqf` | `nsqf` | `mult` | `frob_p` | `frob_q` | `frob_tw` | `max_sqf_err` | `max_nsqf_err` |
|---|---|---|---|---|---|---|---|---:|---:|
| `F_3` | `[1]` | `27/27` | `12/12` | `324/324` | `36/36` | `36/36` | `36/36` | `8.01e-16` | `1.23e-15` |
| `F_5` | `[1]` | `25/25` | `5/5` | `484/484` | `42/42` | `42/42` | `42/42` | `5.29e-16` | `2.22e-16` |
| `F_7` | `[1]` | `49/49` | `7/7` | `676/676` | `45/45` | `45/45` | `45/45` | `3.44e-16` | `0.00e+00` |
| `F_9` | `[1, 0]` | `81/81` | `9/9` | `784/784` | `60/60` | `60/60` | `60/60` | `1.36e-15` | `0.00e+00` |
| `F_9` | **`[0, 1]`** | `9/9` | `0/0` | `784/784` | **`30/60`** | `60/60` | `60/60` | `0.00e+00` | `0.00e+00` |
| `F_9` | `[2, 0]` | `9/9` | `0/0` | `784/784` | `60/60` | `60/60` | `60/60` | `0.00e+00` | `0.00e+00` |
| `F_25` | `[1, 0]` | `625/625` | `25/25` | `784/784` | `60/60` | `60/60` | `60/60` | `1.37e-15` | `1.97e-31` |
| `F_25` | **`[0, 1]`** | `25/25` | `0/0` | `784/784` | **`36/60`** | `60/60` | `60/60` | `0.00e+00` | `0.00e+00` |
| `F_25` | `[2, 0]` | `25/25` | `0/0` | `784/784` | `60/60` | `60/60` | `60/60` | `0.00e+00` | `0.00e+00` |
| `F_49` | `[1, 0]` | `2401/2401` | `49/49` | `784/784` | `60/60` | `60/60` | `60/60` | `1.66e-15` | `0.00e+00` |
| `F_49` | **`[0, 1]`** | `49/49` | `0/0` | `784/784` | **`41/60`** | `60/60` | `60/60` | `0.00e+00` | `0.00e+00` |
| `F_49` | `[2, 0]` | `49/49` | `0/0` | `784/784` | `60/60` | `60/60` | `60/60` | `0.00e+00` | `0.00e+00` |

### 1.3 `p ∣ e` and `p ∣ c` Local-Ring & Full-Space Tests
- **CRT local cases (`crt_local_verified = true` for 18/18 cases):** `F_9` (`e = 2, 3, 4`), `F_25` (`e = 2, 5, 6`), `F_49` (`e = 2, 7, 8`) for `π` of degrees `1` and `2`. All `p ∣ e` cases match `q^{ed}` identically (`err = 0.0`). On the largest `p ∤ e` case (`F_49, π deg 2, e = 8`), `normed_abs = 678,223,072,849.0023` vs exact `49^7 = 678,223,072,849` (`pred_err = 1.18e-3`, relative error `1.74e-15`; raw absolute sum error `3.74e10` on `~2.25e25` is relative error `1.66e-15`, pure IEEE-754 float64 precision). Same for `F_25, π deg 2, e = 6` (`normed_abs = 9,765,625.0 = 25^5`, `pred_err = 3.56e-9`, rel error `3.65e-16`).
- **Full `V_3` over `F_9` (`p ∣ c`, 729 vectors):** `sqf = 39/39`, `nsqf = 8/8`, `max_err = 3.51e-15`. Coprime sqf pair `(T^3 - T, T^3 - T + 1)` has `H_equal = true`, `gcd_deg = 0`, `G_3 = (1.0, 0.0)`.
- **Full `V_5` over `F_5` (`C = T^5`, `p ∣ c`):** `sum_err_vs_q5 = 0.0`, `normed_abs = 55.901699 = 5^{5/2}`.

### 1.4 Schur Compression `(F, F+1)` and `S2R-2`
- **`(F, F+1)` (`0` sign errors across all invertible pairs):**
  - `F_3 c=3 (6→2)`: `6/6` ok, `det B=0`: `6`, `nsqf`: `12/12`
  - `F_5 c=3 (6→2)`: `65/65` ok, `det B=0`: `15`, `nsqf`: `35/35`
  - `F_5 c=4 (8→4)`: `52/52` ok, `det B=0`: `15`, `nsqf`: `28/28`
  - `F_7 c=3 (6→2)`: `58/58` ok, `det B=0`: `10`, `nsqf`: `22/22`
  - `F_9 c=3 (6→2)`: `62/62` ok, `det B=0`: `72`, `nsqf`: `18/18`
  - `F_9 c=2 (4→2)`: `63/63` ok, `det B=0`: `0`, `nsqf`: `18/18`
  - `F_25 c=2 (4→2)`: `110/110` ok, `det B=0`: `0`, `nsqf`: `10/10`
  - `F_49 c=2 (4→2)`: `114/114` ok, `det B=0`: `0`, `nsqf`: `6/6`
- **`S2R-2` (`0` isotropy/sign errors for constant `h ∈ F_q^*`):**
  - `F_5 n=7, c=5, h=1 (10→6)`: `46/46` ok, `det H_w=0`: `13`
  - `F_5 n=6, c=4, h=1 (8→4)`: `45/45` ok, `det H_w=0`: `12`
  - `F_5 n=6, c=4, h=2 (8→4)`: `44/44` ok, `det H_w=0`: `10`
  - `F_5 n=6, c=4, h=T+1` (`deg h = 1`): **`iso_fail = 39` (`0/0` valid)**
  - `F_7 n=6, c=4, h=1 (8→4)`: `56/56` ok, `det H_w=0`: `9`
  - `F_9 n=6, c=4, x=3, h=1` (script sample with `M₁' = 0`): `det H_w = 0` on `43/43`; standalone check verified `M₁ = T^3+T, M₂ = T^3+2T` gives `det H_w = 2 ≠ 0` while `M₁ = T^3+1, M₂ = T^3+2` and `M₁ = T^3+T, M₂ = T^3+T+1` both give `det H_w = 0`.
  - `F_9, F_25 n=5, u=2, c=3, x=2`: `0/0` pairs (no distinct monic `M₁ ≠ M₂` mod `J` at `x = u`).

### 1.5 Round 5 Companions (`isotropy`, `Jacobi`, `Fourier–Hankel`, `Parseval G_c`, `L(z, f_x)`, `‖U‖_{2→2}`)
- **Euler-trace isotropy & Jacobi duality:** `3,080/3,080` isotropy (`F_9 c=2,3`, `F_9 tw=[1,1]`, `F_25 c=2`, `F_49 c=2`); `620/620` Jacobi (`max_err ≤ 9.58e-14`); non-coprime (`8,8,8,4,2`) and non-sqf (`4,9,4,2,1`) counterexamples confirmed nonzero.
- **Fourier–Hankel inverse:** `600/600` (`120/120` across each of 5 configs, `max_err ≤ 1.72e-15`).
- **Parseval `G_c(C₁, C₂)`:** rank law **`2,186/2,186`** (`max_err ≤ 1.39e-16`); `gcd` cancellation + small-reduced-degree formula **`1,087/1,087`** (`max_err ≤ 1.39e-16`), including `49` verified non-squarefree `gcd` cases (`6+3+34+2+4`).
- **`L(z, f_x)` functional equation:** verified on `F_3, F_5, F_9 (tw=[1,0],[0,1]), F_25, F_49` (`max_fe_err ≤ 3.49e-14`).
- **Operator norm `‖U‖_{2→2}` (`U(x, F) = q^{-c/2} f_x(F)`):**
  - `F_3, c=3 (p ∣ c)`: `2.5528679681` (`const_row_lb = 1.9148542155 > √3`)
  - `F_5, c=2`: `2.2360679775 = √5` (`const_row_lb = 2.2360679775`)
  - `F_9, c=2`: `3.0 = √9` (`const_row_lb = 3.0`)
  - `F_9, c=3 (p ∣ c)`: `4.5033311554 > √9` (`const_row_lb = 3.1446603774`)

---

## Part 2 — Standalone Lean 4.36.0 Formalization (`lean/`)

- **Toolchain & Dependencies:** `leanprover/lean4:v4.36.0`, Mathlib rev `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, fully standalone copy (no junctions; `allowNonModules = true`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `pp.unicode.fun = true`).
- **Note on prebuilt Mathlib source:** An earlier local checkout contained only a partial Mathlib tree stopping at `MeasureTheory` (missing `NumberTheory`/`RingTheory`/build artifacts), so packages were copied read-only from the complete cached Mathlib 4.36.0 build (both source dirs untouched).
- **Hygiene & Axiom Check:** **25 `.lean` files, 3,001 lines, max 159 L/file**. Sequential `lake build` passed on every module + root `ASGauss` with **0 errors, 0 warnings**. `lean/AXIOMS_LOG.txt` verifies **135/135** public theorems/lemmas depend strictly on `{propext, Classical.choice, Quot.sound}` (`bad = 0`, `sorryAx = 0`).

### Module Map (`lean/`)

| Module | Lines | Key Verified Declarations |
|---|---:|---|
| `ASGauss/Defs.lean` | 143 | `resInf`, `polyTr`, `eulerTr`, `powSum`, `hankelMat`, `quadChar`, `quadGauss`, `fChar`, `polyOfVec`, `vecOfPoly`, `twistAddChar`, `parsevalG`, `IsMonicDeg`, `polyMu` |
| `ASGauss/ResInf.lean` | 158 | `resInf` linearity, cancellation `resInf_mul_right`, base change `resInf_map`, `polyTr_mul`, `polyTr_pow` |
| `ASGauss/CharacterCore.lean` | 157 | `fChar_mul` (complete multiplicativity), `fChar_pow_char_eq_one`, `fChar_frobenius_p`, `fChar_frobenius_twisted`, `fChar_frobenius_q` |
| `ASGauss/QuadChar.lean` | 156 | `sum_addChar_mul`, `quadChar_mul`, `quadChar_eq_euler`, `card_sq_eq` |
| `ASGauss/GaussSumBasic.lean` | 115 | `quadGauss_mul_star`, `norm_quadGauss`, `quadGauss_twist`, `quadGauss_scale` |
| `ASGauss/SymDiagAux.lean` | 80 | `blkMat`, `blkMat_mul`, `blkMat_transpose`, `blkMat_det_zero_col`, swap congruence |
| `ASGauss/SymDiag.lean` | 122 | `exists_nonzero_diag_congr`, `exists_congruent_diagonal` (char `≠ 2`) |
| `ASGauss/SymGauss.lean` | 151 | `sym_quad_gauss_nondeg`, `norm_sym_quad_gauss`, `fourier_sym_quad` |
| `ASGauss/PowerSeriesAux.lean` | 74 | `geom_mul_one_sub`, `coeff_trunc_inv_unique`, `deriv_finset_prod` |
| `ASGauss/PowerSeriesLogDeriv.lean` | 121 | `coeff_geom_deriv_term`, `coeff_logDeriv_truncated` |
| `ASGauss/HasseDavenport.lean` | 157 | `powSum_two_eq` (`s₂ = a₁² - 2 a₂`, even when `p ∣ m`), `monicsFinset`, `sum_monic_fT` |
| `ASGauss/HasseDavenportMain.lean` | 158 | `irrLe`, `sum_powerset_neg_one_pow`, `prod_one_sub_expand`, `trace_sq_eq_powSum` |
| `ASGauss/HasseDavenportEuler.lean` | 159 | `exists_monic_irred_factor`, `isCoprime_of_monic_irred_ne`, `coeff_S_mul_PN` |
| `ASGauss/HasseDavenportTheorem.lean` | 112 | `hasseDavenport_quad` (any finite extension `L / K` of odd finite field `K`) |
| `ASGauss/MobiusCRT.lean` | 146 | `sum_fChar_mul_coprime`, `polyTr_eq_trace_adjoinRoot` |
| `ASGauss/LocalGauss.lean` | 121 | `localFactor`, `local_ring_gauss_sum` (`p ∣ e` and `p ∤ e`) |
| `ASGauss/MobiusRep.lean` | 133 | `sum_fChar_prod_prime_powers`, `asGauss_general`, `asGauss_sqf` |
| `ASGauss/Stickelberger.lean` | 101 | `isUnit_det_hankelMat_sqf`, `stickelberger_hankel`, `fourier_hankel_inverse` |
| `ASGauss/Companions.lean` | 138 | `eulerTr_isotropic`, `eulerTr_sq_isotropic`, `eulerTr_sharp_even`, `polyTr_sq_eq_hankel`, `parsevalG_gcd_cancel`, `norm_parsevalG_eq_rank`, `fourier_hankel_of_isUnit` |
| `ASGauss/ParsevalCRT.lean` | 73 | `sum_fChar_crt_twist` |
| `ASGauss/ParsevalSmall.lean` | 116 | `parsevalG_small_reduced` (`2 d' ≤ c`, coprime sqf) |
| `ASGauss/SchurComp.lean` | 150 | `schur_char_invertible`, `sign_sumComm_fin`, `det_fromBlocks_zero_left`, `schur_char_isotropic` |
| `ASGauss/TwinIsotropy.lean` | 58 | `twin_diag_isotropy`, `twin_W_diag_isotropic` |
| `ASGauss/TwinSchur.lean` | 74 | `twin_schur_compression` (conditional on explicit congruence matrix `hcongr`) |
| `ASGauss.lean` | 28 | Root aggregator module importing all 24 library modules |

---

## Honest Separation: 100% Lean-Verified vs Python-Only Claims

| Claim / Lemma | Status | Notes |
|---|---|---|
| Complete multiplicativity `f_x(F₁ F₂) = f_x(F₁) f_x(F₂)` (incl. non-coprime) | **100% Lean-verified** (`fChar_mul`) | Zero extra assumptions beyond monic `F₁, F₂`. |
| Char-`p` collapse `f_x(F^e) = 1` when `p ∣ e` | **100% Lean-verified** (`fChar_pow_char_eq_one`) | Also audited in Python on `F_5, F_9, F_25, F_49`. |
| `p`-Frobenius invariance `f_{x^p} = f_x` (for `Frob_p`-inv `ψ₀`), exact twisted law `f_{x^p, ψ_c} = f_{x, ψ_{c^{q/p}}}`, unconditional `f_{x^q} = f_x` | **100% Lean-verified** (`CharacterCore.lean`) | Fixes Erratum #1; all monic `F` (sqf and non-sqf). |
| Quadratic Hasse–Davenport over any odd finite extension `L / K` | **100% Lean-verified** (`hasseDavenport_quad`) | Pure algebraic proof via `s₂` + truncated `PowerSeries` log-derivative. |
| Theorem AS-Gauss (general non-sqf & squarefree `μ(C)`, incl. `p ∣ e`, `p ∣ c`) | **100% Lean-verified** (`asGauss_general`, `asGauss_sqf`) | Direct CRT + `local_ring_gauss_sum`. |
| Hankel invertibility, Stickelberger `(-1)^c μ(C) = χ₂(det H_C)`, Fourier–Hankel inverse | **100% Lean-verified** (`Stickelberger.lean`) | No Vandermonde det required. |
| Euler-trace isotropy on `V_{⌊c/2⌋}` & exact sharp boundary `-C.coeff (c - 1)` | **100% Lean-verified** (`Companions.lean`) | Fixes Spark A `= 1` ambiguity (Erratum #5). |
| Parseval `G_c` `gcd` cancellation, rank law `q^{-rk(H₁ - H₂)/2}`, small-reduced-degree formula | **100% Lean-verified** (`Companions.lean`, `ParsevalSmall.lean`) | Exact for all monic `(C₁, C₂)` (incl. non-sqf `D`). |
| Schur-complement sign laws & `(F, F+1)` diagonal isotropy | **100% Lean-verified** (`SchurComp.lean`, `TwinIsotropy.lean`) | Exact for `c ≥ 1`, `deg P < c`. |
| `(F, F+1)` Schur compression `μ(F) μ(F+1) = χ₂((-1)^{c+w}) χ₂(det Schur)` | **Lean-verified modulo `hcongr`** (`TwinSchur.lean`) | Matrix congruence witness `P` with `IsUnit P.det` is passed explicitly as a hypothesis (not constructed in Lean); concrete `(F, F+1)` pairs audited in Python (`530/530` ok). |
| `S2R-2` constant-`h` Schur compression (`w = ⌊n/2⌋ + 1`) | **Python-only (`[N]`)** | Verified for `h ∈ F_q^*` (`191/191`); `deg h = 1` failure (`39/39`) and `det H_w = 0` rate documented. |
| Euler-trace Jacobi duality `∑ ψ₀(tr_C(A x²)) = g^c χ₂((-1)^{c(c-1)/2}) (A/C)` | **Python-only (`[N]`)** | Verified `620/620` across `F_9, F_25, F_49`; coprime & sqf counterexamples confirmed. |
| `L(z, f_x)` functional equation, Weil root magnitude, `p ∣ deg x` collapse | **Python-only (`[N]`)** | `max_fe_err ≤ 3.49e-14`; `deg L = 2 deg x - 1` for `p ∤ deg x`. |
| Operator norm `‖U‖_{2→2}` (`2.553` at `F_3 c=3`, `√5` at `F_5 c=2`, `3.0` at `F_9 c=2`, `4.503` at `F_9 c=3`) | **Python-only (`[N]`)** | Confirms `≥ √q` lower bound from constant rows and `> √q` at `p ∣ c`. |

---

## Reproduction Commands (from `wave_s14/s14_2_as_gauss_lean4/`)

- **Python audit:** `py -3 -B -I scripts/audit_s14_2_as_gauss.py` (exit `0`, writes `results/s14_2_results.json`).
- **Lean build (sequential to avoid Windows parallel OOM):** inside `lean/`, run `lake build <module>` sequentially across all 24 `ASGauss.*` modules followed by `lake build ASGauss` (exit `0`, `0` warnings).
- **Axioms audit:** exact `#print axioms` log stored in `lean/AXIOMS_LOG.txt` (`135/135`, only `{propext, Classical.choice, Quot.sound}`).
