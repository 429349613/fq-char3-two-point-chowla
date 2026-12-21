# Odd-Characteristic Universal Downward Push (`ALL-CASE 66-Cell` Framework) & Historical Chronology Archive

- **Author / Contributor**: **`nap`** (`@CappuChira`, `nap <249539153+CappuChira@users.noreply.github.com>`)
- **Archive Date**: `2026-12-17` (UTC+8)
- **Target Problem**: Unconditional downward push of the threshold $q_0$ for fixed-$q$ binary Goldbach & twin primes over odd finite fields $\mathbb{F}_q[T]$ ($q = p^a \ge 3$), designed to meet small-odd-$q$ ($q = 3, 5, \dots$) routes via the **Gevrey-$G^2$ 66-Cell** interface (`CappuChira/fq-char2-superpoly-chowla` `v1.0.0`, `Theorem 1.3` & `Proposition 9.1`).
- **Zero-Overlap Boundary**: Strictly disjoint from collaborator `@429349613`'s Char-3 routes `S206`, `S212`, `S214`–`S278` (see [`HANDOFF_GUIDE.md`](HANDOFF_GUIDE.md) §2).

---

## 1. Verifiable Public & Local Research Chronology (Research Timestamps)

### 1.1 Earlier Public GitHub Milestones (`CappuChira/*` & `OurGoldbachProofs/*`)

All timestamps below are directly verifiable from public GitHub commit history / repository metadata (UTC):

| Repository (GitHub) | Created (UTC) | Last Pushed (UTC) | Contribution Scope |
|---|---|---|---|
| [`CappuChira/fq-goldbach-twins-bihomogeneous`](https://github.com/CappuChira/fq-goldbach-twins-bihomogeneous) | `2026-12-01T04:27:45Z` | `2026-12-03T15:11:29Z` | Bihomogeneous Segre–Katz Betti bounds for fixed-$q$ binary Goldbach, twin primes, and short-interval Chowla over $\mathbb{F}_q[T]$ |
| [`CappuChira/fq-goldbach-twins-lean-full`](https://github.com/CappuChira/fq-goldbach-twins-lean-full) | `2026-12-02T05:02:43Z` | `2026-12-03T15:11:31Z` | Full-paper Lean 4.36.0 (`mathlib4@fc4f59e5`) formalization of the bihomogeneous Segre–Katz Betti bounds |
| [`CappuChira/fq-char2-full-chowla-collapse`](https://github.com/CappuChira/fq-char2-full-chowla-collapse) | `2026-12-02T19:17:02Z` | `2026-12-15T18:18:19Z` | Elementary all-order arbitrary-shift Chowla cancellation down to $q=2$ ($\mathbb{F}_{2^r}[T]$) |
| [`CappuChira/fq-char3-chowla-legendre`](https://github.com/CappuChira/fq-char3-chowla-legendre) | `2026-12-08T08:52:34Z` | `2026-12-08T08:52:41Z` | Unconditional $\mathbb{F}_3[T]$ & $\mathbb{F}_9[T]$ Chowla and Goldbach cancellation (597 Lean 4.36 theorems, 0 `sorry`) |
| [`CappuChira/fq-char2-binary-goldbach`](https://github.com/CappuChira/fq-char2-binary-goldbach) | `2026-12-14T09:41:08Z` | `2026-12-15T18:18:25Z` | Fixed-$q$ uniform binary Goldbach (`1+1`) in characteristic two ($q \ge 2^{13}$) |
| `OurGoldbachProofs/NappuHidda-fq-goldbach-tools` (org toolkit) | `2026-12-14T12:05:46Z` | `2026-12-16T17:40:35Z` | `afabeb6` (Dec 14, Exps 1–15 + `OddQSylvesterCert.lean`) -> `a61961a` (Dec 16 UTC, full `Exp 1`–`Exp 309` & 11 certs) |

### 1.2 Minute-Level Odd-$q$ Compact-Box & `ALL-CASE 66-Cell` Development Timeline (UTC+8)

Complete per-file original timestamps and SHA-256 digests for all **291** archived odd-$q$ artifacts are recorded in [`TIMELINE_AND_SHA256SUMS.tsv`](TIMELINE_AND_SHA256SUMS.tsv):

- **2026-12-14 (37 files, `17:47:30` – `23:35:46 +08:00`)**:
  - `17:47:30`–`18:20:30`: Compact-box probe `exp1`, upper-triangular Sylvester elimination `exp2`, zero-Mathlib kernel certificate `OddQSylvesterCert.lean`, $p$-threshold probe `exp4`, and Gysin $2j>L$ no-go audit `exp3`.
  - `22:52:02`–`23:35:46`: Colab GPU $q=3$ $m=4,5$ sweep log (`exp29_colab_gpu_m4_m5_results.md`) and `OddQChar3AlgebraicBridgesCert.lean` (`23:10:27`).
- **2026-12-15 (165 files across full `00:05:34` – `23:46:45 +08:00`)**:
  - `00:05:34`–`19:16:08`: 8 additional standalone zero-Mathlib Lean 4.36.0 kernel certificates (`OddQChar3DiagAndLatticeCert.lean`, `OddQAndZAnalyticBridgesCert.lean`, `OddQLargeMediumDownwardCert.lean`, `OddQMediumLandauAndGL2Cert.lean`, `OddQDBPelletAndSmoothBoxCert.lean`, `OddQDBRichertAndR3bSmoothSplitCert.lean`, `OddQMglobAGLAndDeflatedKlPPCert.lean`, `OddQP3WallHBSemiprimeAndGapSweepCert.lean`), alongside `exp49_colab_gpu_results.md` (`03:13:41`) and downward-push scripts breaking below `359.593` and `45.563`.
- **2026-12-16 (`00:02:57` – `19:00:05 +08:00`)**:
  - `12:39:26`–`16:03:07`: Closing `ALL-CASE 66-Cell` pipeline — zero-FFT `(G2)` with 1-step $T^q-T$ Frobenius resonance shift (`exp295`, `13:59:02`), zero-matrix-squaring `S4`/`S6` (`exp300`/`exp303`/`exp307`, `15:06:07`), matrix-free `P`-space & `Tr(U_r^4)` anti-Spike (`exp302`/`exp306`, `15:06:54`), `0`-`r`-loop congruence bridge & `S23`–`S25` Rank-1/`w_adv` stress (`exp305`/`exp309`, `15:20:40`), and unified 66-cell cross-coupling audit (`exp301`, `16:03:07`).
  - `16:14:29`–`19:00:05`: Consolidated `ODD_Q_COMPACT_BOX_BLUEPRINT.md` (`835 KB`), `RESEARCH_NOTEBOOK.md` (`464 KB`), and `HANDOFF_GUIDE.md` (`18:59:51`).
  - `23:38:06`–`23:56:32`: Consolidated **Round 4 + K01/K02 Independent Audit** (`round4_plus_k01_k02_audit/`, 33 files: 9 proof documents, 6 compiled Mathlib Lean 4.36.0 modules totaling 91 theorems, exact `Fraction` K01/K02 & Assault A/B audits), formally retiring `exp295` (`d_2 >= q` resonance failure + `N02/N03/N04`) in favor of Round 4's pointwise-in-$H$ operator norm reduction (`Outer.md` O2).

---

## 2. Contents & Honest Progress Matrix

### 2.1 Directory Inventory

| Path | Count / Size | Description |
|---|---|---|
| [`HANDOFF_GUIDE.md`](HANDOFF_GUIDE.md) | 1 file | Concise `ALL-CASE 66-Cell` takeover guide, zero-overlap boundary with `S271`–`S278`, honest status matrix, last-mile tasks, and verified dead-ends |
| `round4_plus_k01_k02_audit/` | **33 files** | Consolidated Round 4 verification package (`round4/`, 30 files incl. **91 compiled Mathlib Lean 4.36.0 theorems**) + exact `Fraction` audits of K01/K02 (`k01_funnel_and_k02_audit.py`) & Routes A/B (`assault_A_B_exact_audit.py`) + [`SUMMARY_AND_AUDIT_REPORT.md`](round4_plus_k01_k02_audit/SUMMARY_AND_AUDIT_REPORT.md) |
| `docs/ODD_Q_COMPACT_BOX_BLUEPRINT.md` | 1 file | Master technical blueprint (see especially `Sec 285`–`Sec 308`) |
| `docs/RESEARCH_NOTEBOOK.md` | 1 file | Chronological research log |
| `docs/exp29_colab_gpu_m4_m5_results.md`, `docs/exp49_colab_gpu_results.md` | 2 files | Colab GPU sweep logs (`m=4,5` and `exp49`) |
| `lean_certs/OddQ*.lean` | **10 files (972 theorems/lemmas)** | Standalone zero-Mathlib Lean `v4.36.0` kernel certificates (detailed below) |
| `scripts/*.py` | **276 files** | Pure-stdlib Python 3.10+ probe & audit scripts covering odd-$q$ (`exp1`–`exp309`, excluding standalone `exp*_Z_*.py`) |
| [`TIMELINE_AND_SHA256SUMS.tsv`](TIMELINE_AND_SHA256SUMS.tsv) | 324 rows | Chronological table sorted by original source mtime (`mtime_utc8`, `mtime_utc`, `bytes`, `sha256`, `relative_path`) |
| [`SHA256SUMS.txt`](SHA256SUMS.txt) | All files | Complete SHA-256 verification ledger |

### 2.2 Standalone Zero-Mathlib Lean 4.36.0 Kernel Certificates (`lean_certs/`, 972 Declarations Total)

| Certificate File | `theorem`/`lemma` Count | Original Timestamp (`+08:00`) | Latest Lean `v4.36.0` Check |
|---|---:|---|---|
| `OddQSylvesterCert.lean` | 11 | `2026-12-14T17:56:09+08:00` | Previously checked (`afabeb6`); skipped in aborted fast-push re-run |
| `OddQChar3AlgebraicBridgesCert.lean` | 116 | `2026-12-14T23:10:27+08:00` | `rc=0, err=0` (Dec 17 fast-push check) |
| `OddQChar3DiagAndLatticeCert.lean` | 147 | `2026-12-15T00:05:34+08:00` | `rc=0, err=0` (Dec 17 fast-push check) |
| `OddQAndZAnalyticBridgesCert.lean` | 276 | `2026-12-15T11:53:22+08:00` | `rc=0, err=0` (Dec 17 fast-push check) |
| `OddQLargeMediumDownwardCert.lean` | 76 | `2026-12-15T15:47:34+08:00` | `rc=0, err=0` (Dec 17 fast-push check) |
| `OddQMediumLandauAndGL2Cert.lean` | 74 | `2026-12-15T16:42:08+08:00` | `rc=0, err=0` (Dec 17 fast-push check) |
| `OddQDBPelletAndSmoothBoxCert.lean` | 66 | `2026-12-15T17:08:31+08:00` | `rc=0, err=0` (Dec 17 fast-push check) |
| `OddQDBRichertAndR3bSmoothSplitCert.lean` | 66 | `2026-12-15T18:02:05+08:00` | `rc=0, err=0` (Dec 17 fast-push check) |
| `OddQMglobAGLAndDeflatedKlPPCert.lean` | 66 | `2026-12-15T18:33:39+08:00` | `rc=0, err=0` (Dec 17 fast-push check) |
| `OddQP3WallHBSemiprimeAndGapSweepCert.lean` | 74 | `2026-12-15T19:16:08+08:00` | Timed out / stopped before completion in Dec 17 fast-push check |

*(All 10 files have `import Mathlib` count = 0 and `axiom` declaration count = 0.)*

### 2.3 Honest Mathematical Status Matrix (incl. Round 4 + K01/K02 Audit)

- **What is rigorously proved in Round 4 (`round4_plus_k01_k02_audit/`)**:
  - **Pointwise-in-$H$, projection-free operator norm reduction (`round4/Outer.md` O2)**: For real signed Vaughan weights ($U = V = n/16$) across all 66 cells ($d, b \ge 128k$, $d + b \le 296k$, $n = 400k$), $\sup_H q^{-(d+b)/2} \max\{\|M - S_{\mathrm{deep}}\|_{\mathrm{op}}, \|R_{76k} - S_{\mathrm{deep}}\|_{\mathrm{op}}\} \le q^{-18k + o(n)}$, completely bypassing the refuted `exp295` (`N02/N03/N04`).
  - **91 compiled Mathlib Lean 4.36.0 (`fc4f59e5`) theorems** across `AngleBudget.lean` (6), `GramPoint.lean` (26), `HalfConductor.lean` (13), `OperatorBudget.lean` (13), `RectangleBudget.lean` (17), and `SparseUnitary.lean` (16), all checked with zero `sorryAx` and zero analytic axioms injected.
  - **Quantitative method obstruction (`round4/JointTest.md`)**: No proof relying solely on single-character Hayes–Weil bounds `(R3)` can exceed `34k` squared saving ($q_0 \ge 417.572 > 359.593$).
- **Historical Early Pipeline Status (`exp295`–`exp309`) & Superseded Claims**:
  - **`(G2)` `exp295` (SUPERSEDED / REFUTED asymptotically)**: Although `exp295` closed finite tests (`n <= 10`) without FFT/loops, the Round 4 audit (`round4/DAG19_review.tsv` + `assault_A_B_exact_audit.py`) proves the shift $\deg((H - P_{\mathrm{shift}}) \bmod (T^q - T)) \ge d_2$ is mathematically impossible once $d_2 \ge q$ (since $\deg(F \bmod (T^q - T)) \le q - 1$), alongside counterexamples on `N02/N03/N04`. Superseded by Round 4 `Outer.md` O2.
  - **`54`-Cell Hybrid & `(G1)` (`exp306`/`exp307`/`exp309`)**: `exp306`/`exp307` removed `opM_lat` (`F49`) and matrix squaring, leaving 1D row inner products unclosed; `exp309` `0`-`r`-loop `[1^4]` fails `S23`–`S25` Rank-1/`w_adv` counterexamples; `exp320` Landreau + Hölder leaves a `79.5k`-wide uncovered Type-II band $d_b \in (34.5k, 114k)$ on $(37, 37)$.
- **Exact Remaining Blockers Keeping `q_0 < 359.593` Open (`round4/check_progress.py --gate` exits `2`)**:
  - **`K01` (`R06` / `H02`)**: At $e=182k, c=218k, j=36k$, current squared saving is `0` vs. the required `35k` for `< 359.593` (invariant under $(U, V)$ across all 66/66 cells); Paths 1A ($Q=PA$ + Sawin–Shusterman) and 1B ($S_{\mathrm{deep}}$ cross-mod $E$ swap) are exact no-gos (`audit_extensions/k01_funnel_and_k02_audit.py`).
  - **`K02` & `L02`**: Outer vector $\ell^2$ budget, non-2 leading coefficient, prime powers $\pi^r$, Gevrey boundary matching, and the end-to-end Lean theorem remain open pending `K01`.

### 2.4 Verified Dead-Ends (Do Not Repeat)

1. **`exp295` `(G2)` $T^q - T$ resonance avoidance for $d_2 \ge q$ & `N02/N03/N04`** (`round4/DAG19_review.tsv`, `assault_A_B_exact_audit.py`).
2. **K01 Path 1A ($Q=PA$ + Sawin–Shusterman) & Path 1B ($S_{\mathrm{deep}}$ cross-mod $E$ swap)** (`k01_funnel_and_k02_audit.py` — `44k` dead zone, `34k` `(R3)` ceiling, Betti $2^{Y_2}$ / $2^e$ blowup to $q_0 \ge 9,931$).
3. **`exp320` Landreau + Hölder on real signed Vaughan weight $w_2$** (`assault_A_B_exact_audit.py` — `79.5k` uncovered Type-II band $d_b \in (34.5k, 114k)$).
4. `opM_lat = (\sqrt{d_{max,M}}+\sqrt{d_{max,N}})^2` (`exp303` `F49`) — fails `40.0 < 100.0` on $10\times 10$ Rank-1 matrix.
5. Universalization of `0`-`r`-loop `[1^4]` under Rank-1 / `w_adv` / Hadamard matrices (`exp309` `S23`–`S25`).
6. `Q_2` equidistribution under `S43` Rank-1 Spike (`exp293` / `exp298`), uncentered `+m/2` inflation (`exp272`/`exp303`), Gysin $2j > L$ wall (`exp3`), Cartier–Manin (`exp12`), trace Gauss dual (`exp11`), 1D fixed-$B$ CF pencil (`exp9`), and parity-swapping dual CF collar (`exp15`).

---

## 3. Quick Reproduction

```bash
# Verify SHA-256 manifests
sha256sum -c SHA256SUMS.txt
(cd round4_plus_k01_k02_audit/round4 && sha256sum -c SHA256SUMS.txt)

# Run Round 4 + K01/K02 honest verification & exact Fraction audits
(cd round4_plus_k01_k02_audit && python -I -B -X utf8 round4/replay.py --mode python)
(cd round4_plus_k01_k02_audit && python -B -I audit_extensions/k01_funnel_and_k02_audit.py)
(cd round4_plus_k01_k02_audit && python -B -I audit_extensions/assault_A_B_exact_audit.py)

# Verify standalone zero-Mathlib Lean 4.36.0 certificates
for f in lean_certs/*.lean; do lean "$f"; done
```

---

## 4. Sprint Update (2026-12-21, UTC+8): Equal-Degree `22/125 > 1/6` Positivity Transfer, `AS-Gauss` Lean 4.36.0 & Refereed Four-Theorem Pack

See [`equal_deg_positivity_and_sprint_audit/README.md`](equal_deg_positivity_and_sprint_audit/README.md) for:
- **`equal_deg_positivity/`**: Hostile audits (`S15-1`, `S16-1`) transferring `hexagon:2612.01695v1` Part II's `>= 22/125 = 0.176 > 1/6` positivity lower bound (`[T*]`, qualitative, NOT `1 + o(1)`) to equal-degree twin primes and equal-degree Goldbach over every fixed odd prime power $q = p^r \ge 3$ (incl. `q = 5, 7`, all 134 open odd fields $< 719$, `625`, and char `3`), with `[EQ-PATCH-2a/2b]` red-team fixes.
- **`asgauss_and_refereed_theorems/`**: Standalone Lean `v4.36.0` `ASGauss` library (`25` files, `135/135` standard axioms, `0` `sorry`), 17-page Tectonic PDF of the four repaired theorems (`KUZ-Th(Q_0)`, `Branch-I` rigidity, `S_Mob`, downgraded & repaired `S5.2-1`), and Waves S1–S14 obstruction atlas.
- **`dec2026_frontier_transfer/`**: Gate-0 audit & transfer checks of four Dec 17–20, 2026 mechanisms (incl. Wroński `hexagon:2612.04011v1` Appendix D).

---

## 5. Sprint Update (2026-12-21, UTC+8): `ChenPosV2` Lean 4.36.0 (`213/213` Theorems), Kloosterman-Square `Adm_{B^2}` Duality & Unconditional $\mathbb{F}_q[T]$ Polylog Cofactor Blueprint (`Waves S21–S24`)

See [`equal_deg_positivity_and_sprint_audit/waves_s21_s24_chenpos_v2_and_kloosterman/README.md`](equal_deg_positivity_and_sprint_audit/waves_s21_s24_chenpos_v2_and_kloosterman/README.md) for:
- **`ChenPosV2` (`wave_s24/s24_2_chenpos_v2_lean_build/lean_chen_pos_v2/`, Lean `v4.36.0` + Mathlib `fc4f59e5`)**: `106` files, `9,224` lines, `lake build --wfail` exit `0` (`0` errors, `0` warnings), **`213/213`** public theorems strictly in `{propext, Classical.choice, Quot.sound}` (`0` `sorry`/`native_decide`/custom axioms/RH/GRH imports), certifying equal-degree positivity cores **`p=3 >= 9201/10000` (`5.23x`)**, **`p=5 >= 8284/10000` (`4.71x`)**, **`p=7 >= 7906/10000` (`4.49x`)**, and **`all odd p>=3 >= 7023/10000` (`3.99x`)**, plus **`L3810Lemma.lean`** (`481` lines). Analytic Part II error budgets remain explicit `[T*]` hypotheses in `master_v2_of_budgets`.
- **Kloosterman-square `Adm_{B^2}` duality (`wave_s24/s24_1_zp_shift_target_ab/`)**: Exact $B$-decoupled duality `K_b(M_1, M_2)` (`err <= 2.98e-15` at $a=0,1$), `[T]` Frobenius-split collision bound `N_hit <= 7 q^{(1-1/p)b}`, and squarefree `op(K_b - diag)/MP = 0.456–0.774`, reducing level `1-o(1)` `Adm_{B^2}` BDH for `d_{x,h}` to `||K_b - diag||_op << q^{o(N)}`.
- **`U_L^p` quotient theorem & audited `K=20` polylog cofactor blueprint (`waves_s21`–`s24`)**: 3-line $U_L^p$ quotient theorem eliminating 100% of $q^{2a}$ on $G_{B^2}$; hostile-audited `zenodo:25208409` upgrade to $K=20$ (`C_tot = 7,365,322,096,325` at `arcQ=2.001` or `10,387,844,769,002` at `arcQ=3`) over $\mathbb{Z}$ (under established Alpöge Nov 2026 Dirichlet GRH) and **100% unconditionally via Weil RH 1948** over $\mathbb{F}_q[T]$ (all fixed $q \ge 3$, plus $q=2$ with $T(T+1)$ parity).

---

## 6. Final Sprint Update (2026-12-21, UTC+8): `Part2Core` (`158/158`) + `NapNewTheorems` (`157/157`) Lean 4.36.0 & `K=14 + Good2_μ` Synergy (`Waves C1 & S25`)

See [`equal_deg_positivity_and_sprint_audit/waves_c1_s25_part2core_naplean_and_synergy/README.md`](equal_deg_positivity_and_sprint_audit/waves_c1_s25_part2core_naplean_and_synergy/README.md) for:
- **`Part2Core` (`158/158` decls) & `NapNewTheorems` (`157/157` decls)**: Both standalone Lean `v4.36.0` + Mathlib `fc4f59e5` libraries independently compiled (`lake build --wfail`, `0` errors / `0` warnings) and audited via dual `#print axioms` + live `env.constants` (`315/315` strictly in `{propext, Classical.choice, Quot.sound}`, `0` `sorry`/`native_decide`/custom axioms/RH/GRH imports; combined with `ChenPosV2`, **`528/528`** pure standard-axiom declarations verified on `2026-12-21`).
- **`C1-3 + C1-4` Hostile-Audited Synergy (`S25-2`, `PROOF_FQ_UNCOND_POLYLOG.md`)**: Composing `I1–I4` (`K = 20 -> 14`) with Max-Load Bohr-cluster `Good2_μ` (`γ: 3+2ε -> 2+ε`) yields unconditional Weil-RH $\mathbb{F}_q[T]$ polylog cofactor-Goldbach/twin-primes blueprints (`q ≥ 3` + `q=2` w/ `T(T+1)` parity; `a=1` NOT breached): **Tier 1 (`μ=1`) `3,143,391,625`**, **Tier 2 (`μ=2`, NEW zero-gap `[T]` Lemma B) `290,547,392`** (`25,350×` vs S24-3), and **Tier 3 (`μ→∞`, `[T*]`) `15,941,831`** (`462,012×` vs S24-3). Track $\mathbb{Z}$ matches under established Alpöge Nov 2026 Dirichlet GRH.
- **Kloosterman-Square & `M_2` Honest Tools/Obstructions (`S25-1`, `C1-5`)**: Exact multiplicative CRT `P_B`, unconditional `Ω(q^{2b/p}/b)` disproof of uniform `|K_b| ≪ q^{-b}` at all odd `p ≥ 3`, exact Type-I `K_b^{rat}` & `L_b(τ_1,τ_2)` operators, `Gap K2` obstruction for `cor:odd-smooth`, and H-averaged `M_2` retirement.
