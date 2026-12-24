# Part IV: Twin Primes and Goldbach Representations over Finite Fields, Odd-Characteristic Shifted-Prime Möbius Cancellation, Exponential Chowla, and Cartier Slices

**Authors & Collaborators:**
- **Changlong Du** (Independent Researcher, ORCID: [0000-0002-2506-2270](https://orcid.org/0000-0002-2506-2270))
- **Zihao Shen** (University of Oxford, ORCID: [0009-0004-8224-569X](https://orcid.org/0009-0004-8224-569X))
- **Haoyu Wang** (Northeast Agricultural University, [ORCID 0009-0004-8109-1764](https://orcid.org/0009-0004-8109-1764), [email](mailto:mianyuanchaofanhenhaochi@neau.edu.cn))
- **Zhengwang Luo** (Sichuan University, ORCID: [0009-0003-2405-648X](https://orcid.org/0009-0003-2405-648X)) — joint two-proof preprint [`hexagon:2612.02389`](https://hexagonmath.org/abs/2612.02389)

**Zenodo DOI:** [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25242478.svg)](https://doi.org/10.5281/zenodo.25242478) (Concept DOI: `10.5281/zenodo.25242478`; `v0.1.0`: [`10.5281/zenodo.25242479`](https://doi.org/10.5281/zenodo.25242479); `v0.2.0`: [`10.5281/zenodo.25282923`](https://doi.org/10.5281/zenodo.25282923); `v0.3.0`: [`10.5281/zenodo.25286331`](https://doi.org/10.5281/zenodo.25286331); `v0.4.0`: [`10.5281/zenodo.25332635`](https://doi.org/10.5281/zenodo.25332635); `v0.5.0`: [`10.5281/zenodo.25333904`](https://doi.org/10.5281/zenodo.25333904) · `v0.6.0` [`10.5281/zenodo.25573704`](https://doi.org/10.5281/zenodo.25573704))
**Series:** Part IV of the finite-field Chowla & Goldbach series (following Part I [`CappuChira/fq-char2-full-chowla-collapse`](https://github.com/CappuChira/fq-char2-full-chowla-collapse), Part II [`CappuChira/fq-char2-chowla-monodromy`](https://github.com/CappuChira/fq-char2-chowla-monodromy), Part III [`429349613/fq-char2-superpoly-chowla`](https://github.com/429349613/fq-char2-superpoly-chowla), and odd-characteristic companion [`CappuChira/fq-char3-chowla-legendre`](https://github.com/CappuChira/fq-char3-chowla-legendre))  
**License:** MIT

---

## Papers Included in This Repository

### 1. On Twin Primes and Goldbach Representations over Finite Fields
Changlong Du, Zihao Shen and Haoyu Wang

[Preprint 2612.03481](https://hexagonmath.org/abs/2612.03481) · [English PDF](paper/all-finite-fields-twin-goldbach/main.pdf) (55 pages) · [中文 PDF](paper/all-finite-fields-twin-goldbach/main_zh.pdf) (47 pages) · [Release v0.6.0](https://github.com/429349613/fq-char3-two-point-chowla/releases/tag/v0.6.0)

**All four parts of Theorem 1.1, including uniform existence over every fixed finite field, are verified in Lean 4.36.0.** The proof of `Article.theorem_1_1` takes only a field and a finite enumeration. Its dependencies contain no `sorry`, `admit` or `native_decide`. The axiom audit found only `propext`, `Classical.choice` and `Quot.sound`.

- [Main proof archive](paper/all-finite-fields-twin-goldbach/FullPaper11.zip) with 2,224 source modules, the expanded statement, the audit of 77,539 declarations and the kernel replay record. [Reproduction instructions](paper/all-finite-fields-twin-goldbach/VERIFICATION.md) and [claim ledger](paper/all-finite-fields-twin-goldbach/claim_ledger.md).
- [Lemma 3.2 supplement](paper/all-finite-fields-twin-goldbach/lemma32) on the averaged second moment with fixed product data. [Additional proofs](paper/all-finite-fields-twin-goldbach/AdditionalProofs.zip) for Proposition 2.6 and the hyperbola cancellation in Theorem 1.3(4).
- [Previous verification archive](paper/all-finite-fields-twin-goldbach/OddTwin-Lean436-verification.zip) with the original component proofs and finite certificates.

- **Main results**
  - **Theorem 1.1 (Unconditional Uniform Existence & Exact Asymptotics):** For every fixed finite field $\mathbb{F}_q$ ($q = p^a \ge 2$), both the twin-prime and binary Goldbach conjectures hold unconditionally and uniformly in all admissible shifts/reflections for sufficiently large $n$. Exact $1 + o_q(1)$ Hardy--Littlewood asymptotics hold uniformly for every $q = 2^a \ge 2$, every $q = 3^a \ge 3$, every odd prime power $q \ge 1087$, and $q = 625$.
  - **Theorems 1.1(4), 1.3(1) and 6.2.** The fourth-moment argument separates shared primes and applies divisor inversion to coprime denominators. It removes a triangle of area $1/6384$. The uniform bound $E(q) \le 0.00389$ also follows from Proposition 4.5(1) before this excision. Table 2 combines the excision with Branch I to give $E(5^a) \le 0.000206$ and $E(7^a) \le 0.000543$.
  - **Theorem 1.3 & Theorem 6.8 (Automorphic/Cohomological Frontiers & Möbius--Hyperbola Core):** Sixfold reflection collapse, squarefree hyper-Kloosterman $\mathrm{Kl}_3$ Type I/II deletion, restricted-sphere and Laurent-variance spectral identities, and an exact unrough Möbius--hyperbola decomposition with exponential cancellation over $52.26\%$ ($10217/19551$, exact area $10217/39102$) of the upper triangle across all fixed $q \ge 2$, alongside certified 4-variable Euler-characteristic, Cartier deweighting ($\Omega(n^{-1/2}) \gg n^{-4}$), and parity-LP obstructions.

### 2. Uniform Shifted-Prime Möbius Cancellation and Bilinear Factor Operators over Fixed Odd Finite Fields (`v0.3.0`, [`hexagon:2612.02853`](https://hexagonmath.org/abs/2612.02853))
- **Authors:** Changlong Du, HY Wang, Zihao Shen
- **Preprint:** [`hexagon:2612.02853`](https://hexagonmath.org/abs/2612.02853) (`2612.02853v1`)
- **Files:** `paper/odd-shifted-prime-mobius/` (`main.pdf`, `main_zh.pdf`, `main.tex`, `main_zh.tex`, `refs.bib`, `claim_ledger.md`, `SUBMITTED.md`)
- **Main Results (written proof + zero-float finite checks; Lean 4 formalization pending):**
  - **Theorem 1.1:** For every fixed finite field $\mathbb{F}_q$ of odd characteristic ($q = p^k$, $p \ge 3$), $f \in \{\mu, \lambda_{\mathrm{L}}\}$, and every $\varepsilon > 0$,
    $$\sup_{\lambda_0, h} \frac{1}{\pi_q(n)} \left|\sum_{P \in \mathcal{P}_n} f(\lambda_0 P + h)\right| \ll_{q,\varepsilon} n^{-1/2+\varepsilon},$$
    uniformly over all admissible positive shifts ($\lambda_0 = 1$, $0 \ne h \in \mathcal{V}_n$) and affine/Goldbach reflections ($\lambda_0 \in \mathbb{F}_q^\times \setminus \{1\}$, $h \in (1 - \lambda_0)T^n + \mathcal{V}_n$), together with separate cancellation of the rough four- and five-prime layers $T_4(\kappa), T_5(\kappa)$.
  - **Theorem 1.2:** For the unweighted bilinear factor matrix $K_h(A, B) = f(\lambda_0 AB + h)$ on $cn \le a \le (1/2 - c)n$,
    $$\|K_h\|_{\mathrm{op}} \ll_{q,c,\varepsilon} q^{n/2} n^{-1/2+\varepsilon}, \qquad Q_a \ll_{q,c,\varepsilon} q^{2n} n^{-2+\varepsilon},$$
    with a segment-hit decomposition $K_h = K_{\mathrm{hit}} + K_{\mathrm{low}}$ achieving arbitrary polynomial saving $\|K_{\mathrm{hit}}\|_{\mathrm{op}} \ll_{q,c,\varepsilon,A} q^{n/2} n^{-A}$.
  - **External inputs:** Solely the Weil--Rhin Riemann hypothesis for mixed Hayes $L$-functions.

### 3. Binary Goldbach Approximations, Pure One-Dimensional Exponential Chowla, and Cartier Slices in Characteristic Three (`v0.3.0`, [`hexagon:2612.02854`](https://hexagonmath.org/abs/2612.02854))
- **Authors:** Changlong Du, HY Wang, Zihao Shen
- **Preprint:** [`hexagon:2612.02854`](https://hexagonmath.org/abs/2612.02854) (`2612.02854v1`)
- **Files:** `paper/char3-goldbach-and-cartier-slices/` (`main.pdf`, `main_zh.pdf`, `main.tex`, `main_zh.tex`, `refs.bib`, `claim_ledger.md`, `SUBMITTED.md`)
- **Main Results (written proof + exact rational certificates & zero-float checks; Lean 4 formalization pending):**
  - **Theorem 1.1 (Part 1, $\mathbb{F}_3[T]$):**
    - *(a)* Natural-scale $\gg \mathcal{X}_h$ shifted-prime and binary Goldbach representations with $\mu^2(G(P)) = 1$, $p^-(G(P)) > n/17$, and $\Omega(G(P)) \in \{1, 3\}$ ($\ge 0.0168\,\mathcal{X}_h$) or $\{2, 4\}$ ($\ge 1.813\,\mathcal{X}_h$).
    - *(b)* Exact two-sided binary Goldbach cofactor projection deleting $u + v \le (38/35 - \eta)n$ via cubic scaling and 8-variable Adolphson--Sperber tori, plus pure 1D deletion of $8\min(u, v) + 7\max(u, v) \le (8 - \eta)n$ via exact fractional additive energy.
    - *(c)* Explicit Hayes Weil-RH zero-$1+1$ countermodel $\Lambda_{\mathrm{fake}}(F) = 3\,\mathbf{1}_{c_{n-1}(F)=0}\Lambda(F)$ ruling out one-sided/half-degree progression shortcuts.
  - **Theorem 1.2 (Part 2, all fixed $\mathbb{F}_{3^k}[T]$):** Intrinsic Hilbert-projection upgrade of two-point Chowla and linear-level progressions for $\mu, \lambda_{\mathrm{L}}$ to uniform exponential decay $O_q(q^{-c_q n})$ using solely 1D mixed Bombieri--Weil bounds.
  - **Theorem 1.3 (Part 2, $\mathbb{F}_3[T]$ Cartier slices):** Zero-second-derivative slice Type I equidistribution strictly to $2/3$ (via Deligne Weil II + tame GOS), flat-slice shifted-prime cancellation ($h_2 = 0$), general-$h_2$ exception bound $O_{a_0}(\xi^{-2}\log n)$, non-flat double-symbol cancellation to $2/9$ (with a $(2/3, 2/9)$ abstract partition countermodel), and exact three-axis norm $\|M_0\|_{\mathrm{op}} = 3^{n/4+o(n)}$.

### 4. Two Independent Proofs of the Two-Point Chowla Conjecture in Characteristic Three (`v0.1.0` / `v0.2.0`)
- **Authors:** Zhengwang Luo, Changlong Du, HY Wang
- **Preprint:** [`hexagon:2612.02389`](https://hexagonmath.org/abs/2612.02389) (`v2`)
- **Files:** `paper/joint-two-proofs/` (`main.pdf`, `main_zh.pdf`, `main.tex`, `main_zh.tex`, `refs.bib`, `SUBMITTED.md`), standalone Part II files `paper/main.{tex,pdf}`, `paper/main_zh.{tex,pdf}`, `paper/derivation_zh.md`, `paper/claim_ledger.md`, and `lean_desk_manifests/part2_goldbach_desk_11_verified.json`.
- **Lean 4.36.0 Verification:** **19/19** modular community tasks accepted on `goldbach.tech` (8/8 Part I + 11/11 Part II, every manifest reporting axioms strictly within `{propext, Classical.choice, Quot.sound}` and `rests_on = []`).

---

## Complete Proof Manuscripts (`manuscripts/`)

Full detailed working derivation manuscripts backing the `v0.3.0` papers (copied verbatim with preserved SHA-256 digests):

| Manuscript | Scope | SHA-256 |
|---|---|---|
| `manuscripts/S272_BEYOND_ONE_SIXTH_TARGET_SIEVE_AND_1P1_BREAKTHROUGH_F3.md` | Branches V/VI/VI+, signed linear sieve, $\{1,3\}$ & $\{2,4\}$ representations | `d07dc072f1da1f3d2782a86fc2c165df6816fb8cd152515986909c0af7a35a7f` |
| `manuscripts/S273_ALL_F3K_1D_EXPONENTIAL_CHOWLA_AND_PARITY_AUDIT.md` | Pure-1D exponential two-point Chowla across all $\mathbb{F}_{3^k}[T]$ | `50ab72f4d1f88e245205fa9dd5ecf6fa8a38f8e456de8d5e61e540aa1da312fa` |
| `manuscripts/S275_INTRINSIC_1D_EXP_LIOUVILLE_SHORT_H_AP_AND_UNIT_VAR_F3K.md` | Intrinsic coordinate closure, Liouville & linear-level AP exponential bounds | `66a44aec64f04b54953a6ae2a392df2c61eadf946aada5e85a589678102f5be1` |
| `manuscripts/S276_INDEPENDENT_AUDIT_FOUR_FIVE_NET_AND_SIGNED_COFACTOR_F3.md` | Two-sided cofactor projection, cubic scaling, 6-corner 8-var tori ($38/35$) | `66f3ae80985f5e9f245e42ee425f225f693b8c9be036182c1bbcb0f359d9710d` |
| `manuscripts/S277_CREATIVE_BREAKTHROUGH_HIGH_RANK_AND_UU_F3.md` | Exact fractional additive energy ($8\min+7\max$), Hayes $\Lambda_{\mathrm{fake}}$ obstruction | `107e92424b914f4d44ff6b8b861adf19fcd1209972c47cc4c71549c3fa5c1503` |
| `manuscripts/S278_CARTIER_SLICE_AND_UNWEIGHTED_KH_FULL_MOBIUS_F3.md` | Uniform shifted-prime Möbius ($n^{-1/2+\varepsilon}$), unweighted $K_h$, Cartier slices | `9a92ddc029c015fe987b1b9a119aa599af9807bbeb5fd3cc52854f66904caeed` |

---

## Standalone Zero-Float Python 3.14 Verification Scripts (`python/`)

All scripts use pure Python 3.14 standard library (`int`, `fractions.Fraction`, exact $\mathbb{Z}[\omega]$ arithmetic) and pass with **0 failures** under `py -3.14 -I -B`:

### Part II (`hexagon:2612.02389`, 98,289 checks)
| Script | Checks | Fail | SHA-256 |
|---|---:|---:|---|
| `python/verify_conic_parseval_engine.py` | 23,134 | 0 | `78bf633da3449ea8fa626bec3f35b0b176ffa9f29579bbf23b32904ef68f37a6` |
| `python/verify_cubic_box_poisson.py` | 2,702 | 0 | `ae076015bfb6f35807387b96abd7d9399fe5a4eb118dc9d13708312f013b0312` |
| `python/verify_four_link_certificate.py` | 13,836 | 0 | `9da84a7edd9e5e7507ec9a09fe4669a0a06bdcfa8c1aa8a7122f0f41f7d4db0a` |
| `python/verify_char3_upgrades_fq_liouville_ap.py` | 58,617 | 0 | `64076e8c92aece575bbcba52a0ca206fdab6f37358a86c812871a36fbc88c1f3` |

### `v0.3.0` Papers (`S272`–`S278` + supplementary edge-case audits)
| Script | Checks | Fail | SHA-256 |
|---|---:|---:|---|
| `python/verify_s272_beyond_one_sixth_and_1p1_f3.py` | 9,181,498 | 0 | `7aaf0eea92a2defa1c533defa3293d37f18b69001a1efe1848a8b6f2e6218b57` |
| `python/verify_s276_four_five_and_signed_cofactor_f3.py` | 3,329,130 | 0 | `576b4abaecbec19e7a0476ff71f73d2e07c5287697594a317dfca5c79a959f89` |
| `python/verify_s277_high_rank_and_uu_f3.py` | 71,499 | 0 | `5c8b70f703a5f80e5bd3e41aee2ad914ffb0cd060bc0aac630d3f996aa2e9a38` |
| `python/verify_s273_all_f3k_1d_exponential_chowla_and_parity.py` | 317,731 | 0 | `e006c1a77a68b2cdfda6d1123c2dd8ff9b19970e08d3dd1f61cc8882e70e8c9b` |
| `python/verify_s275_intrinsic_1d_exp_short_h_and_unit_var.py` | 134,600 | 0 | `6815da273c2b43d8aebf4652f1386fbbce6817be14f68ebf2484fc3b049c7432` |
| `python/verify_s278_cartier_and_kh_f3.py` | 797,160 monic polys (5 suites) | 0 | `3a2f50279dea84a641c09e692afe8ea368d9fec012c3e0239f8ba4310b126c48` |
| `python/audit_s278_check.py` | Supplementary edge-case audit | 0 | `6cd1f390a0207ddbd81240b8a13487fe0893c6213da889e7eddd9feb9a8fdb3b` |
| `python/audit_s278_sec5_7.py` | Supplementary §§5–7 audit | 0 | `4e189296b7696115efc6286acce150a7429472cb2ada032980c11399fcaadee3` |

### Twin primes and Goldbach over finite fields ([verification scripts](paper/all-finite-fields-twin-goldbach/scripts/))
| Script | Scope | Fail | SHA-256 |
|---|---|---:|---|
| `verify_merged_clean_bounds.py` | Pre-excision auxiliary mesh and independent $N=7200$ grid | 0 | `c0258dcfc0a5443a1508d5360f22362c315551b5c1f788438da09987d7cb8f92` |
| `verify_s300_all_odd_fq_lower_bound.py` | Zero-automorphic $520{,}710$-rect bound ($E \le 0.016477$) | 0 | `08b92b1e957f7938cfb091d88eb957637c2b7e41d5e552d95a440a6fabc6b780` |
| `verify_s302_full_asymptotic_pocket.py` | Exact rational $5v + 2u > 3$ margins & $\Delta_{\mathrm{rem}}$ vertices | 0 | `7b7a90f086d394e671b1e50d3c1cd639310f749f080ba8ace7e1d07a3c992c7f` |
| `verify_s304_minor_arc_and_kl3.py` | Sixfold reflection collapse, AP 4th moment, $\mathrm{Kl}_3$ GOS | 0 | `52b9a104f9a8c380259875916b10868c4b90435914bbfdfef9b9022fa180ef68` |
| `verify_s305_cp_dispersion.py` | $48{,}324$ five-form checks, Laurent variance, Walsh–Hadamard | 0 | `e9bd126382b603bb5fcce87db709f5527401a5ecbcc1a087d229c1bac8922eb5` |
| `verify_s306_ab_collision_ledger.py` | $10{,}229$ collision-CRT and pairing checks | 0 | `c36619eff8300f7699bc82107ea09502b9f50e0170dd7ec132d990986e482259` |
| `verify_s307_rk_cartier.py` | Wronskian, $2\times$ smoothness, pure-$D$ Cartier $R_0^k$ reduction | 0 | `da3fd4f7d3142aa6c55846ecada3d911c678147c9b520cadadc1dc0f3543b66b` |
| `verify_s308_breach_quadrature.py` | Post-excision auxiliary mesh and hyperbola core areas | 0 | `7971b439d6a41f207c8c3676fe7c2332bb0c16219adf3a181d8bfeaabac663c4` |
| `verify_s308_redteam_oracle.py` | Short-divisor peeling, Parseval wall & finite-field breach checks | 0 | `09509074386eafde2b634c7e6be0116b4ef79fb218814833792aa886f6bc822b` |
| `verify_s308_scout12_master.py` | $3{,}108$ $50$-var $K_4$ $\mathbb{Q}$-LPs (14 preliminary systems and 3,094 certified leaves), $336$ $\mathbb{F}_3[T]$ checks | 0 | `f2a5f01aa28701277cb0bbaaad3fe3e38da0c2d2cc0e3de57ea032d8554cf996` |
| `verify_s308_scout13_master.py` | $3{,}432$ $178$-var $K_6$ $\mathbb{Q}$-LPs & sharpness walls | 0 | `793041c024609e931adfbfabbb9d50b7ce8ee73b107f7d9d19f96f7d17021973` |
| `verify_s309_hyperbola_oracle.py` | $228{,}368$ $\mathbb{Z}[\zeta_3], \mathbb{Z}[\zeta_5]$ reciprocity, Witt–Necklace, parity LPs | 0 | `eec019c21d81120b2069932f99ec9e9f6bdf98b164cff7e97c396efa1762aafa` |
| `verify_branch_I_grid.py` | Table 2. Exact integer upper sums before and after excision | 0 | `ddb2fd6caec7ebeb12e1214a4f14666ace0a63f6f31f41e9fce8a5745f841b86` |
| `verify_k4_reflection.py` | Finite checks of shared primes, divisor inversion and moment exponents | 0 | `d870bfacc0f6b6a78c6799080a4331bb32e413d6113f89e06c3b822ee5cc8bea` |

---

## Honest Scope & Formalization Boundaries

- **Theorem 1.1.** The [standalone proof](paper/all-finite-fields-twin-goldbach/FullPaper11.zip) verifies the two characteristic-two limits, the exact asymptotic statements in parts (2) and (3), all quantitative bounds in part (4), and uniform existence. It also counts the 189 odd orders outside the exact range. The formal proof uses alternative arguments at several steps. Section 7 and the [ledger](paper/all-finite-fields-twin-goldbach/claim_ledger.md) describe the scope.
- **The separate Lean project.** The [repository project](lean/) contains the Hayes character estimates, reflection bounds, geometric arguments and conditional reductions. In particular, `OddTwin.Core.UnifiedMainTheoremClosure` exposes analytic inputs including the Drinfeld and Sawin estimates. These assumptions are absent from `Article.theorem_1_1`. Some intermediate proofs in Sections 2–6 are outside the verified scope.
- **Joint two-point Chowla preprint.** All 19 community tasks for [2612.02389v2](https://hexagonmath.org/abs/2612.02389) were accepted on goldbach.tech with the three standard axioms.
- **Reflection interfaces.** The [support audit](lean/tests/ReflectionInterfaces.md) documents the ordered-box correction on the main branch. The v3 archive preserves the original sources and counts.
- **Earlier component audit.** The fourth-moment certificate adds 52 modules and 61 theorems. The fixed-ray estimate over $\mathbb{F}_5$ and its supporting results add 493 modules and 3,836 theorems. The combined import environment reports 1,106 modules and 12,966 theorems with zero non-standard axioms. See `lean/SUPPLEMENT.md` in the v3 component ZIP for the import and counting conventions.
- **Other papers.** The shifted-prime and characteristic-three Cartier-slice manuscripts (2612.02853 and 2612.02854) have written proofs and exact finite checks. They are outside the main theorem archive.
- **Open problems explicitly not claimed:** Exact $E(q) = 0$ on the remaining $189$ odd prime powers $q < 1087$ ($p \ge 5$, $q \ne 625$), exponential saving on the full unweighted operator norm $\|K_h\|_{\mathrm{op}}$, and exception-free shifted-prime cancellation on non-flat Cartier slices ($h_2 \ne 0$).

---

## Web-Wide Goldbach Literature, Open Frontiers & Obstruction Firewall (`literature/`)

To position this repository (`v0.6.0`) against the broader $\mathbb{F}_q[T]$ and $\mathbb{Z}$ Goldbach research landscape without modifying any published `v0.6.0` paper, Lean archive, or SHA-256 manifest, the self-contained [`literature/`](literature/README.md) directory maintains a machine-validated survey and bibliographic hub (cutoff `2026-12-24 15:30 UTC`, **144** curated entries across arXiv, Hexagon Math, Zenodo, `goldbach.tech`, `goldbach-proofs`, and GitHub):

- **Hub & Machine-Readable Catalog:** [`literature/README.md`](literature/README.md) · [`literature/index.json`](literature/index.json) (`schema`: [`index.schema.json`](literature/schema/index.schema.json)) · [`literature/bibliography.bib`](literature/bibliography.bib) (1-to-1 key parity)
- **Surveys:** [01 State-of-the-Art Benchmarks ($\mathbb{Z}$ & $\mathbb{F}_q[T]$)](literature/surveys/01_state_of_the_art_benchmarks.md) · [02 Finite-Field Frontier 2026](literature/surveys/02_finite_field_frontier_2026.md) · [03 arXiv / Hexagon / Zenodo Synthesis](literature/surveys/03_arxiv_hexagon_zenodo_2026.md) · [04 Lean 4, `goldbach.tech` & GitHub Atlas](literature/surveys/04_formalization_desk_and_github.md)
- **Actionable Attack Map & Pre-Flight Firewall:** [05 Open Frontiers (`OF-1`–`OF-4`) & $\mathbb{F}_q[T] \leftrightarrow \mathbb{Z}$ Transfer Dictionary](literature/surveys/05_open_frontiers_and_fq_z_bridge.md) · [06 Certified Obstructions (`FW-01`–`FW-17`), Retractions, Errata & Ledger Reconciliation](literature/surveys/06_obstructions_errata_retractions.md)
- **Verification:** `python3 -B -I literature/scripts/validate_literature.py` (pure Python 3.10+ stdlib; validates JSON schema, BibTeX parity, relative links, zero-PII hygiene, and `v0.6.0` SHA-256 integrity).
