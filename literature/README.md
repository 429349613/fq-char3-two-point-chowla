# Goldbach, Twin-Prime & Chowla Literature Archive (`literature/`)

**Snapshot Cutoff:** `2026-12-24 15:30 UTC`<br>
**Positioned Repository:** [`429349613/fq-char3-two-point-chowla`](https://github.com/429349613/fq-char3-two-point-chowla) (`v0.6.0`, Zenodo Concept DOI [`10.5281/zenodo.25242478`](https://doi.org/10.5281/zenodo.25242478), `v0.6.0` DOI [`10.5281/zenodo.25573704`](https://doi.org/10.5281/zenodo.25573704))<br>
**Repository Links:** [Repository Overview](../README.md) · [v0.6.0 Claim Ledger](../paper/all-finite-fields-twin-goldbach/claim_ledger.md) · [v0.6.0 Submission Receipt](../paper/all-finite-fields-twin-goldbach/SUBMITTED.md) · [Verification Guide](../paper/all-finite-fields-twin-goldbach/VERIFICATION.md)

---

## 1. Scope & Positioning Relative to `v0.6.0`

This directory is the audited, machine-validated research archive absorbing the classical and `2023–2026-12-24` literature on binary and ternary Goldbach problems, twin primes, Chowla/Elliott correlations, shifted-prime Möbius cancellation, Lean 4 formalization, and certified no-go obstructions across both $\mathbb{F}_q[T]$ and $\mathbb{Z}$.

It is anchored to the immutable `v0.6.0` baseline of **`fq-char3-two-point-chowla`**:

- **Flagship Unification ([`hexagon:2612.03481v2`](https://hexagonmath.org/abs/2612.03481) public = submission receipt `v4`, Zenodo [`10.5281/zenodo.25573704`](https://doi.org/10.5281/zenodo.25573704)):** Establishes **unconditional uniform existence** of both twin primes and binary Goldbach representations over **every fixed finite field** $\mathbb{F}_q$ ($q = p^a \ge 2$), with exact $1 + o_q(1)$ Hardy–Littlewood asymptotics uniformly for all $q = 2^a \ge 2$, all $q = 3^a \ge 3$, every odd prime power $q \ge 1087$, and $q = 625$, and uniform two-sided relative error $E(q) \le 0.00389$ ($E(5^a) \le 0.000206$, $E(7^a) \le 0.000543$) on the remaining **189** odd prime powers ($q < 1087$, $p \ge 5$, $q \ne 625$). All four parts of **`Article.theorem_1_1`** are unconditionally verified in **Lean 4.36.0** (`FullPaper11.zip`: 2,224 modules, 77,539 audited declarations, zero `sorry`/`admit`/`native_decide`, axioms strictly within `{propext, Classical.choice, Quot.sound}`).
- **In-Repo Companions:** Joint characteristic-3 two-point Chowla ([`hexagon:2612.02389v2`](https://hexagonmath.org/abs/2612.02389), 19/19 community Lean 4.36.0 tasks accepted on `goldbach.tech`), uniform odd-characteristic shifted-prime Möbius cancellation & bilinear factor operator $K_h$ ([`hexagon:2612.02853v1`](https://hexagonmath.org/abs/2612.02853)), and characteristic-3 Goldbach approximations, pure-1D exponential Chowla & Cartier slices ([`hexagon:2612.02854v1`](https://hexagonmath.org/abs/2612.02854)).
- **Non-Invasive Immutability:** Adding `literature/` leaves every published `v0.6.0` manuscript, Lean archive, and verification script byte-for-byte untouched; invariant 7 of [`scripts/validate_literature.py`](scripts/validate_literature.py) re-checks the recorded SHA-256 digests against [`SUBMITTED.md`](../paper/all-finite-fields-twin-goldbach/SUBMITTED.md).

---

## 2. 中文导读

本目录（`literature/`）汇总并结构化归档了截至 **`2026-12-24 15:30 UTC`** 跨越有限域 $\mathbb{F}_q[T]$ 与整数环 $\mathbb{Z}$ 的哥德巴赫猜想、孪生素数、Chowla/Möbius 抵消、Lean 4 形式化生态与认证障碍壁垒研究文献，全部数据均可通过纯标准库校验脚本自动复核。

- **相对本仓库 `v0.6.0` 的定位：** 旗舰论文 [`hexagon:2612.03481v2`](https://hexagonmath.org/abs/2612.03481)（公开版 `v2` = 投稿回执 `v4` = Zenodo [`10.5281/zenodo.25573704`](https://doi.org/10.5281/zenodo.25573704)）在 **Lean 4.36.0** 中无条件验证了任意固定有限域 $\mathbb{F}_q$（$q = p^a \ge 2$）上主定理 `Article.theorem_1_1` 的全部四个部分（2,224 个模块、77,539 条声明，仅依赖标准三公理 `{propext, Classical.choice, Quot.sound}`）；对全部 $q=2^a$、$q=3^a$、奇数 $q \ge 1087$ 与 $q=625$ 给出精确 $1+o_q(1)$ 渐近公式，并在余下 **189** 个小奇素数幂域上给出一致相对误差界 $E(q) \le 0.00389$。
- **六大文献综述与结构化索引：** 下表直链六篇专题综述（全局基准、2026 有限域前沿、三平台预印本全景、Lean 4 / `goldbach.tech` / GitHub 生态、开放前沿 `OF-1`–`OF-4` 与 $\mathbb{F}_q[T]\leftrightarrow\mathbb{Z}$ 迁移桥、认证死胡同防火墙 `FW-01`–`FW-17` 与撤稿勘误库）以及 1 对 1 同步的 [`index.json`](index.json) 与 [`bibliography.bib`](bibliography.bib)。
- **认识论与边界纪律：** 严格区分八级认识论标签与六类平台命名空间（严禁混用 `arXiv:`、`hexagon:`、`zenodo:`）；明确界定 Levent Alpöge 于 2026 年 11 月完成的 Lean 4 形式化 RH / Dirichlet GRH 仅覆盖 **$\mathrm{GL}(1)$**（尚未完成传统期刊同行评审），**并未解决整数二元哥德巴赫猜想（`1+1`）**，且本仓库全部 $\mathbb{F}_q[T]$ 定理均不依赖整数 RH/GRH。
- **一键复验：** 在仓库根目录运行 `python3 -B -I literature/scripts/validate_literature.py`，可同时检验全部文件编码、JSON Schema、BibTeX 键一一对应、开放前沿与防火墙引用完整性、相对链接有效性、零本地路径/零凭据卫生以及 `v0.6.0` 核心发布物的 SHA-256 完整性。

---

## 3. Archive Navigation

| File | Role | Contents & Key Artifacts |
|---|---|---|
| [`surveys/01_state_of_the_art_benchmarks.md`](surveys/01_state_of_the_art_benchmarks.md) | Survey 01 | Classical-to-`2026-12-24` benchmark ledger across $\mathbb{Z}$ and $\mathbb{F}_q[T]$: binary/ternary Goldbach, exceptional sets, Chen / $(1+\alpha)$ sieves, Linnik powers of 2, small cofactors, bounded prime gaps, primes in AP, and Chowla/Elliott records. |
| [`surveys/02_finite_field_frontier_2026.md`](surveys/02_finite_field_frontier_2026.md) | Survey 02 | Deep-dive into the Nov–Dec 2026 $\mathbb{F}_q[T]$ revolution: $q$-threshold compression ($10^{200} \to 2.74\times 10^7 \to 1511 \to 1087 / 709 \to$ all $q \ge 2$), char 2 & char 3 closures, uniform shifted-prime Möbius, Cartier slices, and comparison with `QSSXHH`, `CappuChira`, `l-tinuviel`, and Li–Li. |
| [`surveys/03_arxiv_hexagon_zenodo_2026.md`](surveys/03_arxiv_hexagon_zenodo_2026.md) | Survey 03 | 2023–`2026-12-24` cross-platform preprint & dataset synthesis across arXiv, Hexagon Math, and Zenodo, including `2612.03481` public vs. receipt version alignment and full cross-site alias registry. |
| [`surveys/04_formalization_desk_and_github.md`](surveys/04_formalization_desk_and_github.md) | Survey 04 | Lean 4.36.0 formalization stack audit (Alpöge RH/Dirichlet GRH multi-kernel check, `FullPaper11.zip`, `OddTwin`, `elliotglazer/ternary-goldbach`), `goldbach.tech` live desk metrics, `goldbach-proofs` Discussions intelligence, GitHub orgs, sibling `goldbach-integer-parity`, and mirror-drift audit. |
| [`surveys/05_open_frontiers_and_fq_z_bridge.md`](surveys/05_open_frontiers_and_fq_z_bridge.md) | Survey 05 | Actionable post-`v0.6.0` open frontier map (**`OF-1`–`OF-4`**), the $\mathbb{F}_q[T] \leftrightarrow \mathbb{Z}$ transfer dictionary (`T1`–`T9` working transfers vs. `N1`–`N7` certified failures), and cross-pollination research agenda. |
| [`surveys/06_obstructions_errata_retractions.md`](surveys/06_obstructions_errata_retractions.md) | Survey 06 | Mandatory pre-flight dead-end firewall (**`FW-01`–`FW-17`**), verified multi-platform retraction/withdrawal/HTTP-410 deletion registry, classical & forum errata, ID-collision forensics, and non-invasive internal ledger reconciliation. |
| [`index.json`](index.json) | Machine Index | Lexicographically sorted canonical JSON registry of all audited works with namespaces, URLs, aliases, domains, epistemic tiers, verification depths, `OF-1`..`OF-4` tags, `FW-01`..`FW-17` tags, and survey back-references. |
| [`bibliography.bib`](bibliography.bib) | BibTeX Database | Balanced-brace BibTeX entries maintaining exact 1-to-1 key parity with `index.json`. |
| [`schema/index.schema.json`](schema/index.schema.json) | JSON Schema | Formal schema specification governing `index.json` structure, controlled vocabularies, and identifier patterns. |
| [`scripts/validate_literature.py`](scripts/validate_literature.py) | Validator CLI | Pure Python 3.10+ standard-library validator enforcing all 7 archive, parity, hygiene, and `v0.6.0` SHA-256 invariants. |

---

## 4. Live Six-Source Sweep Coverage (`2026-12-24 15:30 UTC`)

All counts below reflect direct live public verification completed by `2026-12-24 15:30 UTC`:

| # | Source / Platform | Namespace | Swept Volume | Deep-Verified / Audited Volume | Cutoff / Scope Anchor |
|---:|---|---|---:|---|---|
| 1 | **arXiv** (`math.NT`, `cs.LO`, `cs.AI`) | `arXiv:` | **1,947** unique IDs | **158** live `abs` pages verified; **50** flagship PDFs statement-checked (pp. 1–6); 1,185 Dec 2026 `math.NT` entries; 14 withdrawals/errata/flagged claims audited | [`arXiv:2612.39753v1`](https://arxiv.org/abs/2612.39753v1) (`2026-12-23` UTC) |
| 2 | **Hexagon Math** | `hexagon:` | **2,529** unique works | **179** core works deep-fetched (full version lineage, `withdrawalNote`, `formalizations`, cross-site links); 100% of `math.NT` (2,471 works across `2609`–`2612`, incl. 24 withdrawn); 279 thematic hits | [`hexagon:2612.07245v1`](https://hexagonmath.org/abs/2612.07245v1) (`2026-12-24 15:23 UTC`) |
| 3 | **Zenodo** | `zenodo:` | **835** unique records | **368** mathematical records isolated across 45 landmark lookups, 15 multi-page sweeps, 22 complete Concept version trees, and `HTTP 410` tombstone audit | [`zenodo:25605453`](https://zenodo.org/records/25605453) (`2026-12-24 15:16 UTC`) |
| 4 | **`goldbach.tech` Collaborative Desk** | `goldbach_tech:` | **53** public desks / **25,226** tasks | **19,616** proved / **3,711** open (`goldbach`: 11,850 tasks; `twin-primes`: 810 tasks); live audit of 19/19 proved tasks for `hexagon:2612.02389v2` & administrative closure of `L-goldbach-binary-pointwise-positivity` | Live public JSON API (`2026-12-24` UTC) |
| 5 | **`goldbach-proofs` Discussions** | `github:` | Active Dec 2026 threads & PRs | High-signal audit of `CGandGameEngineLearner/goldbach-proofs` Discussions (`#14047`, `#14018`/`#9571`, `#13917`, `#13885`, `#13746`, `#12590`/`#11713`, `#11283`, `#9840`, `#7427`, `#6747`, PR `#14058`) isolating vacuous hypotheses, finite counterexamples & Lean bottlenecks | Live GitHub Discussions (`2026-12-24` UTC) |
| 6 | **GitHub Research Orgs & Sibling Repo** | `github:` | Multi-org commits, tags & manifests | Direct audit of `OurGoldbachProofs`, `CappuChira`, `QSSXHH`, `NappuHidda`, `lsernau/grh-lean`, `elliotglazer`, `calr3`, `teorth/IEANTN`, mirror-drift checks, and sibling [`429349613/goldbach-integer-parity`](https://github.com/429349613/goldbach-integer-parity) (326 ledger records, 25 obstruction dossiers, 61 research ideas) | Live GitHub raw & Atom feeds (`2026-12-24` UTC) |

---

## 5. Epistemic Tier Definitions

Every entry in [`index.json`](index.json) carries exactly one `epistemic_tier` from the controlled vocabulary below (aligned with the inline provenance tags used across Surveys 01–06):

| `epistemic_tier` | Meaning & Strict Evidentiary Boundary |
|---|---|
| `PR` | Published, peer-reviewed journal article or scholarly monograph. |
| `LEAN_UNCOND` | Machine-checked Lean 4 proof compiling with zero `sorry`, `admit`, or `native_decide`, zero external analytic axioms, and kernel dependencies strictly within `{propext, Classical.choice, Quot.sound}` (or empty `[]` for pure arithmetic certificates). |
| `LEAN_COND` | Machine-checked Lean 4 proof establishing a verified conditional theorem or reduction parameterized by explicitly declared external analytic, cohomological, or RH/GRH hypotheses. |
| `PP` | Unrefereed preprint (`arXiv:`, `hexagon:`, `zenodo:`, or public working manuscript) with a written proof; traditional journal peer review pending. |
| `PY_CERT` | Standalone zero-float exact rational, integer, or cyclotomic Python verification script/certificate validating finite algebraic identities, interval enclosures, or LP duals (does not replace an asymptotic proof). |
| `COMPUTATIONAL` | Empirical numerical verification, large-scale search table, or benchmark computation (e.g., Goldbach verification up to $4 \times 10^{18}$ or bounded-gap admissible tuple optimization). |
| `OBSTRUCTION` | Certified no-go theorem, parity-barrier countermodel, LP/spectral sharpness wall, or formal refutation ruling out a proof strategy (`FW-01`–`FW-17`). |
| `WITHDRAWN` | Formally withdrawn, retracted, superseded-as-flawed, or tombstoned (`HTTP 410`) claim; enforced biconditionally with `status == "withdrawn"` by the validator so retracted results can never re-enter active citation chains. |

---

## 6. Identifier Namespace Separation Policy

Platform identifiers are **strictly non-interchangeable** and MUST always carry an explicit namespace prefix matching `id_namespace` in [`index.json`](index.json):

- `arXiv:<id>` $\leftrightarrow$ `https://arxiv.org/...` (never `hexagonmath.org`)
- `hexagon:<id>` $\leftrightarrow$ `https://hexagonmath.org/...` (never `arxiv.org`)
- `zenodo:<record_id>` $\leftrightarrow$ `https://zenodo.org/...` or `https://doi.org/10.5281/zenodo...`
- `doi:<doi>`, `github:<owner>/<repo>...`, `goldbach_tech:<id>`

**Verified Cross-Platform Collision Traps Logged in This Archive** (details in [`surveys/03_arxiv_hexagon_zenodo_2026.md`](surveys/03_arxiv_hexagon_zenodo_2026.md) and [`surveys/06_obstructions_errata_retractions.md`](surveys/06_obstructions_errata_retractions.md)):

1. **`hexagon:2610.00350v1` $\ne$ `arXiv:2610.00350`:** Brice Pouly's Liouville reflection preprint (`hexagon:2610.00350v1`, mirrored at `zenodo:22959603`) shares a numeric stem with an unrelated arXiv neural-network paper.
2. **Hallucinated `zenodo:25561691` $\ne$ true `zenodo:25186663`:** Secondary web indexes misattribute `10.5281/zenodo.25561691` (an unrelated EEG software deposit) to Li–Shen's global $1+2$ paper (`arXiv:2612.02559v2`); the authentic Zenodo record is `10.5281/zenodo.25186663` (`v2`, Concept DOI `10.5281/zenodo.24603387`).
3. **Hexagon Public vs. Receipt Versioning (`2612.03481`):** Pre-publication drafts paused/returned for revision incremented internal submission receipts (`v1`, `v2`) without creating public versions; hence public `hexagon:2612.03481v1` (`2026-12-20`) = receipt `v3`, and public `hexagon:2612.03481v2` (`2026-12-23`, `v0.6.0`) = receipt `v4`.

---

## 7. Alpöge Nov 2026 RH / Dirichlet GRH Boundary Disclaimer

On `2026-11-20`, Levent Alpöge (with Anthropic's Claude) released a Lean 4 formal proof of the classical **Riemann Hypothesis (RH)** and **Generalized Riemann Hypothesis for Dirichlet $L$-functions (Dirichlet GRH)** (17.37M lines; compressed `2026-11-25` in `lsernau/grh-lean@72fead10` to 299,902 readable / 76,149 compact lines). All 5 headline theorems passed independent multi-kernel replay (`leanchecker`, `leanchecker-paranoid`, `nanoda`, `con-leche`, `con-ron`, `lean4lean`, `lake comparator --paranoid`) and received Lean FRO / Mathlib Initiative certification (`2026-11-21`) under strictly `{propext, Classical.choice, Quot.sound}`.

To prevent scope creep or silent hypothesis upgrades, every document in this archive enforces three hard boundaries:

1. **Strictly $\mathrm{GL}(1)$ Scope:** Covers only $\zeta(s)$ and Dirichlet $L$-functions $L(s, \chi)$. It does **not** prove Dedekind, Hecke, Artin, or higher-rank automorphic GRH, nor the Elliott–Halberstam or Ratios conjectures.
2. **Peer-Review Status:** As of `2026-12-24`, no traditional human-refereed journal paper accompanying the formal proof has been published; preprints invoking it are explicitly tagged with their stated hypotheses (`Dirichlet GRH`) rather than silently collapsed into unconditional `PR`.
3. **Zero Resolution of Integer Binary Goldbach & Zero Dependency of $\mathbb{F}_q[T]$ Results:** Even full Dirichlet GRH leaves classical integer binary Goldbach (`1+1`) **strictly open** (circle-method exceptional sets remain bounded by the square-root wall $E(X) \ll X^{1/2}(\log X)^{O(1)}$, and the Selberg parity barrier on fixed even $N$ remains intact). **None** of the $\mathbb{F}_q[T]$ theorems in `fq-char3-two-point-chowla` depends on $\mathbb{Z}$-RH or Dirichlet GRH.

---

## 8. Reproduction & Archive Validation

Run the pure Python 3.10+ standard-library validator from the repository root (zero third-party packages required):

```bash
python3 -B -I literature/scripts/validate_literature.py
```

For fast local checks skipping the SHA-256 streaming of the two multi-megabyte Lean ZIP archives (`FullPaper11.zip` and `AdditionalProofs.zip`), pass `--skip-large-zips`:

```bash
python3 -B -I literature/scripts/validate_literature.py --skip-large-zips
```

The validator exits `0` only when all **7 invariants** pass simultaneously:

1. **Required files, UTF-8 & LF hygiene:** Confirms `README.md`, `index.json`, `bibliography.bib`, `schema/index.schema.json`, and all 6 `surveys/0{1..6}_*.md` files exist with valid UTF-8 and LF-only line endings.
2. **Strict `index.json` validation:** Enforces `schema/index.schema.json`, lexicographical sorting by `id`, zero duplicate `id` or `bib_key`, controlled vocabularies, biconditional `withdrawn` $\leftrightarrow$ `WITHDRAWN`, and strict `arXiv:` / `hexagon:` URL namespace separation.
3. **1-to-1 BibTeX $\leftrightarrow$ JSON parity:** Verifies balanced braces across `bibliography.bib`, zero duplicate keys, and exact key-set equality with `index.json`.
4. **Frontier & firewall referential integrity:** Confirms `OF-1`..`OF-4` appear in `surveys/05_open_frontiers_and_fq_z_bridge.md` and `FW-01`..`FW-17` appear in `surveys/06_obstructions_errata_retractions.md`.
5. **Relative Markdown link hygiene:** Verifies every relative Markdown link across `literature/**/*.md` resolves inside the repository (with zero absolute paths or broken targets).
6. **Zero-PII & zero-local-path hygiene:** Scans every file under `literature/` to guarantee zero machine-specific filesystem paths, file URIs, or leaked credentials.
7. **Protected `v0.6.0` artifact SHA-256 verification:** Confirms `main.tex`, `refs.bib`, `main.pdf`, `main_zh.pdf`, `FullPaper11.zip`, and `AdditionalProofs.zip` under `paper/all-finite-fields-twin-goldbach/` match their exact SHA-256 digests recorded in `SUBMITTED.md`.
