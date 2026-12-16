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

---

## 2. Contents & Honest Progress Matrix

### 2.1 Directory Inventory

| Path | Count / Size | Description |
|---|---|---|
| [`HANDOFF_GUIDE.md`](HANDOFF_GUIDE.md) | 1 file | Concise `ALL-CASE 66-Cell` takeover guide, zero-overlap boundary with `S271`–`S278`, honest status matrix, last-mile tasks, and verified dead-ends |
| `docs/ODD_Q_COMPACT_BOX_BLUEPRINT.md` | 1 file | Master technical blueprint (see especially `Sec 285`–`Sec 308`) |
| `docs/RESEARCH_NOTEBOOK.md` | 1 file | Chronological research log |
| `docs/exp29_colab_gpu_m4_m5_results.md`, `docs/exp49_colab_gpu_results.md` | 2 files | Colab GPU sweep logs (`m=4,5` and `exp49`) |
| `lean_certs/OddQ*.lean` | **10 files (972 theorems/lemmas)** | Standalone zero-Mathlib Lean `v4.36.0` kernel certificates (detailed below) |
| `scripts/*.py` | **276 files** | Pure-stdlib Python 3.10+ probe & audit scripts covering odd-$q$ (`exp1`–`exp309`, excluding standalone `exp*_Z_*.py`) |
| [`TIMELINE_AND_SHA256SUMS.tsv`](TIMELINE_AND_SHA256SUMS.tsv) | 291 rows | Chronological table sorted by original source mtime (`mtime_utc8`, `mtime_utc`, `bytes`, `sha256`, `relative_path`) |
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

### 2.3 Honest Mathematical Status Matrix (`[3, 500]`, all 106 odd prime powers)

- **Closed (zero-FFT, zero-congruence-loop, zero-empirical-float)**:
  - **`(G2)` Main-Term Cancellation (`exp295`)**: $q_0 = 21.376$ (`KR`: `16.408 / 11.020 / 9.377`), `8/8 OLS_q < 0`, including 1-step $T^q - T$ Frobenius resonance shift avoidance.
  - **Unified 66-Cell DAG Audit (`exp301`)**: `16.000..30.418 < 45.563` (`GL_2(5/8)`), `14/14` shifted rows leak-free, `8/8 OLS_q <= 0`.
- **De-proxied & Matrix-Square-Free (last-mile analytic closure remaining)**:
  - **`54`-Cell Hybrid (`exp300` -> `exp303` -> `exp307`)**: `S4_q0 = 16.945`, `S6_q0 = 11.845`; `exp307` still evaluates `4`-tuple $B_{Kp}$ and $R_i$ via 1D row streaming inner products (not yet replaced by a closed growing-loop-free analytic dispersion bound).
  - **`(G1)` 4-Tuple & Matrix-Free `P`-Space (`exp302` -> `exp306`)**: `Tr4ex`/`q2Hyb` reaches `16.000` (`66/66`, Spike A/B resistant), while $A_F^2$ in `Tr4ex` still scans 1D row inner products.
  - **`(G1)` `0`-`r`-Loop Congruence Bridge (`exp297` -> `exp305` -> `exp309`)**: `0`-`r`-loop `B173` gives `U=3: 22.392 / U=2: 34.095 < 45.563`, but **`S23`–`S25` Rank-1 / `w_adv` counterexamples** show the cross-$P$ `[1^4]` coefficient `(1+q_fib/q^m)` is NOT a universal matrix inequality and still requires a direct additive Fourier / Weil / Bombieri–Weil proof from $w_{II,\perp U}$ (or reverting to analytic dispersion in the 4-tuple split).

### 2.4 Verified Dead-Ends (Do Not Repeat)

1. `opM_lat = (\sqrt{d_{max,M}}+\sqrt{d_{max,N}})^2` (`exp303` `F49`) — fails `40.0 < 100.0` on $10\times 10$ Rank-1 matrix.
2. Universalization of `0`-`r`-loop `[1^4]` under Rank-1 / `w_adv` / Hadamard matrices (`exp309` `S23`–`S25`).
3. `Q_2` equidistribution under `S43` Rank-1 Spike (`exp293` / `exp298`).
4. Uncentered `+m/2` inflation (`exp272` / `exp303`, blows threshold to `22,211.58`) & empirical calibrated decimals.
5. Unshifted $T^q - T$ field-equation resonance (`exp295` / `exp301`).
6. Gysin $2j > L$ wall (`exp3`), linear characteristic-3 Cartier–Manin matrix (`exp12`), dual trace Gauss sum `HIGH_TAIL` (`exp11`), 1D fixed-$B$ CF pencil (`exp9`), and parity-swapping dual CF collar (`exp15`).

---

## 3. Quick Reproduction

```bash
# Verify SHA-256 manifest (from inside release_nap_odd_q_downward/)
sha256sum -c SHA256SUMS.txt

# Verify standalone zero-Mathlib Lean 4.36.0 certificates
for f in lean_certs/*.lean; do lean "$f"; done

# Run core odd-q ALL-CASE 66-Cell audits (Python 3.10+ stdlib; uses gcc -O3 -fopenmp if present)
cd scripts
python -B -I exp295_allcase_2poly_G2_zero_FFT_and_qpr_Frobenius_resonance_avoidance_closure.py
python -B -I exp306_allcase_2poly_G1_zero_Ur_4tuple_TrUr4_and_matfree_Pspace_closure.py
python -B -I exp307_allcase_2poly_col_McopH_zero_squaring_4cycle_6cycle_S4_S6_closure.py
python -B -I exp309_allcase_2poly_G1_analytic_cong_proof_bridge_and_kurtUB_tightening.py
python -B -I exp301_allcase_2poly_66cell_unified_proof_chain_audit_and_cross_coupling.py
```
