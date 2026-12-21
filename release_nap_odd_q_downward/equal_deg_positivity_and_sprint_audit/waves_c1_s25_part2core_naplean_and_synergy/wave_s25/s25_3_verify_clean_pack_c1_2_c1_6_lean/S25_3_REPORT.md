# Wave S25-3 Report: Independent Hostile Verification, Statement-Fidelity Audit & Repo-Ready Packaging of `Part2Core` (C1-2) and `NapNewTheorems` (C1-6)

- **Author:** `nap`
- **Verdict:** **`LEAN_VERIFIED_CLEAN_PACKED`**
- **Toolchain Verified:** `leanprover/lean4:v4.36.0` + Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`autoImplicit = false`, `relaxedAutoImplicit = false`)
- **Packages Audited:**
  - `Part2Core` (`wave_c1_claude_blitz/c1_2_part2_lean_core/lean_part2_core/`) — `11` Lean files (`10` submodules + root), `2,354` lines, `115,704` bytes, **`158 / 158`** public declarations (`143` theorems, `15` definitions)
  - `NapNewTheorems` (`wave_c1_claude_blitz/c1_6_nap_new_theorems_lean/lean_nap_new_theorems/`) — `7` Lean files (`6` submodules + root), `2,336` lines, `112,125` bytes, **`157 / 157`** public declarations (`134` theorems, `23` definitions)
- **Verification Artifact:** `py -3 -B -I scripts/verify_c1_2_c1_6_lean.py --json results/s25_3_results.json` (`--build` run pre-cleanup: exit `0`, **`OVERALL: PASS`**; static run post-cleanup: exit `0`, **`OVERALL: PASS`**; library SHA-256 identical pre/post cleanup)
- **Academic Calibration:** Classic RH and Dirichlet GRH over $\mathbb{Z}$ are established (Alpöge, Nov 2026, Lean FRO verified; journal peer review pending). Both libraries are completely elementary and import no RH/GRH modules. `arXiv:`, `zenodo:`, and `hexagon:` identifiers are strictly separated (`hexagon:2612.01695v1`).

---

## 1. Executive Summary Matrix

| Metric | `Part2Core` (Wave C1-2) | `NapNewTheorems` (Wave C1-6) | Combined |
|---|---:|---:|---:|
| `lake build --wfail` (live) | exit `0` (`4098` jobs, `0` warn) | exit `0` (`6886` jobs, `0` warn) | **`PASS`** |
| Live `env.constants` audit | `158` (`143` thm, `15` def) | `157` (`134` thm, `23` def) | **`315 / 315`** |
| Custom axioms declared (`axiomInfo`) | `0` | `0` | **`0`** |
| Non-standard axioms used | `0` | `0` | **`0`** |
| Axioms actually used | `{propext, Classical.choice, Quot.sound}` | `{propext, Classical.choice, Quot.sound}` | standard only |
| Comment-stripped forbidden tokens | `0` | `0` | **`0`** |
| RH/GRH or non-whitelisted imports | `0` | `0` | **`0`** |
| Key signature anchor checks | `14 / 14` | `14 / 14` | **`28 / 28`** |
| `AXIOMS_LOG.txt` repro check | bit-for-bit identical | fresh `audit_axioms_and_grep.py` `PASS` | **`PASS`** |
| Python probe cross-check | `174,565 / 174,565` (`0` viol, identical suites) | N/A | **`PASS`** |
| Encoding issues (post-fix) / PII | `0` / `0` | `0` / `0` | **`0` / `0`** |
| Local `.lake/` build cleaned | `27.70 MiB` removed (`packages` junction unlinked first) | `39.23 MiB` removed (`packages` junction unlinked first) | **`66.93 MiB`** |
| Final repo-ready folder size | `220,834` B (`C1_2_REPORT.md` added) | `155,663` B (`C1_6_REPORT.md` added) | `376,497` B |
| Source SHA-256 (pre = post clean) | `442dceba655056de...` | `e6c28f75abb42dff...` | unchanged |

---

## 2. Independent Build, Axiom & Probe Verification

1. **Fresh `lake build --wfail`:** Both libraries compiled cleanly with exit `0`, zero errors, zero warnings (`Part2Core`: `4098` jobs; `NapNewTheorems`: `6886` jobs).
2. **Dual Axiom Auditing:**
   - Re-ran `c1_2`'s `gen_axioms_audit.py hygiene` (`problems=0`, longest file `L3810.lean` at `428` lines, longest declaration `65` lines), `lake env lean AxiomsAudit.lean` (exit `0`), and `gen_axioms_audit.py check` (`audited=158 expected=158 violations=0 missing=0 other=0 verdict=PASS`, bit-for-bit identical to existing `AXIOMS_LOG.txt`). Note: PowerShell redirection defaults to UTF-16LE, so raw output was decoded before passing to `check`.
   - Re-ran `c1_6`'s `scripts/audit_axioms_and_grep.py` (`PASS`, `157` declarations, `36` distinct imports = `30` Mathlib + `6` internal + `0` other, `0` code hits, `2` harmless doc-comment hits in `AxiomsDump.lean`).
   - Independently ran Lean 4.36.0 `env.constants` meta-audits on both libraries (checking every `.thmInfo`, `.defnInfo`, and `.axiomInfo` whose defining module starts with `Part2Core` / `NapNewTheorems`), confirming regex enumeration missed **zero** declarations and **zero** custom axioms exist (`Part2Core`: `143` theorems + `15` definitions, `0` custom axioms; `NapNewTheorems`: `134` theorems + `23` definitions, `0` custom axioms).
3. **Comment-stripped static scan:** Zero occurrences of `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `ofReduceBool`, `reduceBool`, `sorryAx`, `trustCompiler`, `implemented_by`, `extern`, `opaque`, `partial def`, `Float`, `debug_assert`, `RiemannHypothesis`, `GRH`, or `DirichletGRH` in executable code across all `18` library files and both audit helpers.
4. **Python numerical probe (`c1_2`):** `py -3 -B -I scripts/probe_c1_2_part2_core.py` completed in `29.2s` with `TOTAL checks=174565 violations=0 l3810_max_ratio=1/2`, reproducing every suite count identically against the saved `results/probe_c1_2_results.json`.
5. **Minor hygiene fixes applied:**
   - Normalized `c1_2/results/probe_c1_2_stdout.txt` from CRLF to LF (`13,542` B → `13,359` B, zero CR bytes remaining).
   - Fixed a newline-folding bug in the initial draft of `verify_c1_2_c1_6_lean.py` (`\n\s+` collapsed blank lines before `== summary ==`, hiding the last `NapNewTheorems` entry); changed to `\n[ \t]+` and re-verified `PASS` with `--build`.
   - Kept `AxiomsAudit.lean` (`c1_2`) and `AxiomsDump.lean` (`c1_6`) because both compile cleanly under `lake env lean`, carry Zero-PII, and keep the retained audit scripts reproducible out of the box.

---

## 3. Hostile Mathematical Statement-Fidelity Audit

Every key theorem signature was read directly from the `.lean` source and tested for vacuous hypotheses, characteristic/field-size restrictions, quantifier order, `ℕ`-subtraction underflow, and fidelity to the source papers/reports. **Zero false, weakened, or vacuous theorems were found.** The exact `[T]` vs unformalized `[T*]` boundaries are documented below.

### 3.1 `Part2Core` vs. `hexagon:2612.01695v1` Part II & `S23_3_REPORT.md`

| Theorem(s) | Fidelity Check | Scope / Unformalized Boundary |
|---|---|---|
| `wronsk_row_expansion`, `row_relation_pencil` | Exact over any `CommRing R` and unit `lam * lamInv = 1` (generalizes `L3800`'s `lam = 1`). | `wronsk B C := B C' - B' C` (matches `L2768`; opposite sign of `S24_1_REPORT.md`'s `R B' - R' B`, irrelevant to divisibility). |
| `card_jet_zeros_le`, `l3810_card_le`, `l3810_card_mul_pow_le`, `monic_shift` | Exact over any finite field `K` (incl. $\mathbb{F}_{p^r}$ and $p=2$), any `lam : Kˣ`, any irreducible `π ∤ D*S*F`. Edge cases `ℓ = 0`, `π = X`, Subcase 2b verified non-vacuous; `monic_shift` requires `p * ℓ ≤ Δ`. | Slightly stronger than `S23_3_REPORT.md` §3.1 (drops unused `Odd p`, handles `r = 1` degenerate case, does not require `π` monic). Parallel to `ChenPosV2/L3810Lemma.lean` (S24-2). |
| `odd_pattern_test_eq_zero`, `odd_pattern_test_eq_zero_of_safe`, `odd_pattern_test_eq_zero_paper` | Exact over any linearly ordered field, arbitrary `coef`, closed interval `[a, b]` (`1/4 < d`, `0 < a`, `1 - 2d < a`, `b ≤ 1/2`). Cases `|X| = 1, 3, ≥ 5` and even `|X|` verified. | Combinatorial Step 3 only. Analytic Steps 1–2 (`lem:row-tworows-half`, `Rule 3`, `th:row-tworows`, `th:odd-band`, `th:row-multiple`, `O(1/N)` error) are **not** formalized. |
| `cartier_decomposition_char`, `mem_cartierLattice_iff_pairing`, `mem_cartierLattice_iff_dvd_cartier`, `cartier_dot` | Exact over any `CommRing R` (char `p`, incl. `p = 2`) with `IsCoprime B B'`, and over any `[PerfectRing K p]` (all $\mathbb{F}_{p^r}$) in `Car` form (`Car(f)^p = -f^{(p-1)}`). Non-vacuous (`B² R ⊆ L(c₀)`, every class mod `B` lifts). | **Not formalized:** existence of dual **monic bases** `U_i, V_i` and degree law $\sum \deg U_i = pb + \binom{p}{2}$ (`cartier_dot` assumes dual families as inputs); explicit `Fintype.card` index proof `#(L(c₀)/B²R) = q^b`. |
| `odd_rec_direct`, `odd_rec_rank_le`, `odd_rec_rank_eq`, `odd_rec_kernel`, `card_hankel_rank_eq_le` | Exact over any field `k` (any char). Index window `i + r + 1 < l₁ + l₂` gives `l₁ + l₂ - 1 - (r - e)` places; `l₁ + l₂ - 1 - t₁ - e` has zero `ℕ` underflow for `l₂ ≥ 1`, and `l₂ = 0` holds trivially. `e + t₁ ≤ min l₁ l₂` strengthens paper's `<`; `odd_rec_kernel` needs only `e + t₁ ≤ l₁`. Entropy `≤ q^{2r+1}` strengthens `q^{2r + O(log N)}`. | **Not formalized:** `LaurentSeries k` bridge proving Kronecker's equivalence `det H^{e,e} ≠ 0 ↔ gcd(P, Q) = 1` (checked numerically in `probe_c1_2_part2_core.py`, Suite `H_R`: `1,809/1,809`). |

### 3.2 `NapNewTheorems` vs. `S24_1_REPORT.md`, `S22_1_REPORT.md`, and `S20_ALIEN_MECHANISMS_REPORT.md`

| Module / Theorem(s) | Fidelity Check | Scope / Unformalized Boundary |
|---|---|---|
| `S24FrobeniusSplitting` (`natDegree_collisionPoly_le_report`, `card_irreducible_dvd_collisionPoly_le_seven`, `card_proper_hits_le`, `ncard_hitSet_le`, `ncard_hitSet_one_X_le`, `no_sqf_sqf_overlap_mod`) | Exact match to `S24_1_REPORT.md` §2.1 & §4.2: `deg F_H ≤ 8b - 3d - 2` (in fact `≤ 8b - 3d - 10`), `≤ 7` distinct monic irreducibles of degree `b` when `F_H ≠ 0`, `≤ 7 q^{b - ⌈b/p⌉} ≤ 7 q^{(1-1/p)b}` over any finite field `F` of char `p` (`deg M_i < 2b`). Faithfully isolates `degenerateSet` (`F_B = 0`, e.g., `M₁ = M₂` or char-3 `B'' = 0` spikes) and proves `degenerateSet = ∅` for `(1, X)`. | **Not formalized:** `K_b(M₁, M₂)` Kloosterman-square duality identity itself, derivation of `B ∣ F_B` from `Car_fin((ε Z₁ - Z₂)/B²) = 0`, and upper bounds on `degenerateSet` for general `(M₁, M₂)`. |
| `S22QuotientL1`, `S22Cartier`, `S22ULConcrete` (`UL_quotient_bound`, `cartier_pow_mul`, `card_UL`, `UL_pow_char_eq_one_iff`, `natCard_UL_pow_range`, `UL_cartier_fourier_l1_bound`) | Completely hypothesis-free on concrete `U_L = (1 + s F⟦s⟧)/(s^{L+1})` (`truncMk_trunc` proves polynomial representability), `|U_L| = q^L`, `|U_L^p| = q^{k-1}`, `|U_L[p]| = q^{L+1-k}`, `|Z_k| = q^{L-k}`, `U_L^p`-invariance of `Z_k`, `∑_η \|f̂_k(η)\| ≤ √(q^{L-k+1}(q^k - 1)) < q^{(L+1)/2}` for any finite field `F` (incl. `p=2`, $\mathbb{F}_{p^r}$), `k ≥ 1`, `L = p(k-1) + 1`. Same normalization as `S22_1_REPORT.md` §3. | **Not formalized:** Combining with `eq:odd-pattern` / Hayes Weil bound to obtain the `G_{B²}` variance `q^{-d} + q^{pk - p + 2 - d + o(N)}`, exact `‖f̂_{i_min}‖₁ = ((p-1)/p) q^{(L+1)/2}`, and Weapons 1–4. |
| `FrobeniusFibre`, `S20QVdC` (`existsUnique_add_pow_of_derivative_eq`, `frobenius_inverse_reduction`, `vdc_cauchy_schwarz`, `vdc_cauchy_schwarz_correlation`, `qvdc_step`, `qvdc_step_frobenius`) | Exact algebraic core of S20 Theorem 1: unique `F = I(H) + G^p` (perfect field char `p`), `χ(I + G^p) = χ(r + G)` (odd prime `p`, abstract multiplicative `H`-periodic `{0, ±1}`-valued `χ`, `H ∣ r^p - I`), exact zero-boundary subgroup Cauchy–Schwarz and `V_m` shift-invariance over any finite field `F`. | **Not formalized:** Stickelberger–Pellet (`μ(F) = ± χ_{F'}(F)`), CRT root `r_H`, iterating `s` steps (`H_1, ..., H_s`), Pólya–Vinogradov expansion of `1_{V_m}`, **1D Weil bound**, off-diagonal square degeneracy, and final `O_{p,k,ε}(p^{(m - δ n) + o(n)})` bound. |

---

## 4. Safe Windows Junction Unlinking & Cache Integrity

Both `.lake/packages` entries were confirmed via `Get-Item -Force` and `os.lstat` to be NTFS Junctions (`attrs = 0x411`, `IO_REPARSE_TAG_MOUNT_POINT = 0xa0000003`) pointing to the shared cache inside `wave_s16/s16_2_chen_positivity_lean4/lean/.lake/packages` (whose own directory attributes are `0x10`, non-read-only).

1. Initial `cmd /c rmdir` returned exit `5` (`Access is denied`) solely because the `ReadOnly` attribute bit (`0x1`) was set on the two junction entries themselves; our guard aborted before deleting anything.
2. Cleared the `R` bit **only on each junction pointer** via `cmd /c attrib -R /L`, then ran `cmd /c rmdir` (exit `0` on both, `exists_after = False`).
3. Confirmed zero reparse points remained inside either `.lake/`, and confirmed the shared `wave_s16` cache `mathlib/Mathlib.lean` remained intact (`485,137` bytes).
4. Deleted the remaining local `.lake/build` + `.lake/config` directories (`27.70 MiB` + `39.23 MiB` = `66.93 MiB`).
5. Protected read-only reference `research_hub/lean_fq_goldbach_full` was never modified.

---

## 5. Deliverables Produced

- `C1_2_REPORT.md` (inside `wave_c1_claude_blitz/c1_2_part2_lean_core/`)
- `C1_6_REPORT.md` (inside `wave_c1_claude_blitz/c1_6_nap_new_theorems_lean/`)
- `S25_3_REPORT.md` (this file)
- `scripts/verify_c1_2_c1_6_lean.py` (deterministic static + optional `--build` verifier)
- `results/s25_3_results.json` (structured post-cleanup verification payload)
