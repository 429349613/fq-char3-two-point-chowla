# State-of-the-Art Goldbach, Twin-Prime & Chowla Benchmarks ($\mathbb{Z}$ and $\mathbb{F}_q[T]$, Classical to `2026-12-24`)

> **Navigation:** [Literature Index](../README.md) · [2026 Finite-Field Frontier](./02_finite_field_frontier_2026.md) · [Repository Overview](../../README.md) · [Main Paper Claim Ledger](../../paper/all-finite-fields-twin-goldbach/claim_ledger.md)<br>
> **Audit Cutoff:** `2026-12-24 UTC` · **Scope:** Comprehensive verified benchmark ledger spanning integer ($\mathbb{Z}$) and finite-field ($\mathbb{F}_q[T]$) Goldbach, Chen, Linnik, small-cofactor, bounded-gap, primes-in-AP, and Chowla/Elliott records.

---

## 中文导读

本综述以 **`2026-12-24 UTC`** 为核验截点，系统梳理古典至 2026 年末关于**整数环 $\mathbb{Z}$** 与**有限域多项式环 $\mathbb{F}_q[T]$** 上哥德巴赫（Goldbach）猜想、孪生素数猜想及 Chowla/Elliott 相关性问题的最新前沿基准，并严格区分五类认识论/验证等级：`[PR]`（同行评议期刊/专著）、`[LEAN-UNCOND]`（Lean 4 无条件标准公理机检证明）、`[LEAN-COND]`（Lean 4 条件归约/依赖外部解析假设）、`[PP]`（预印本，待传统同行评议）与 `[PY-CERT]`（零浮点精确有理数/代数 Python 证书）。

**核心态势校准（2026 年 12 月）：**
1. **2026 年 11 月 Alpöge 的 Lean 4 RH/Dirichlet GRH 证明边界：** Levent Alpöge 于 `2026-11-20` 发布经典黎曼猜想（RH）与 Dirichlet $L$-函数广义黎曼猜想（Dirichlet GRH）的 Lean 4 形式化证明（`2026-11-21` 通过 Lean FRO 与 Mathlib Initiative 独立内核重放）。必须严格界定其边界：（i）范围仅限 **$\mathrm{GL}(1)$**（$\zeta(s)$ 与 Dirichlet $L(s,\chi)$，不涵盖一般 Hecke/自守 $L$-函数、Ratios 猜想或 Elliott–Halberstam 猜想）；（ii）截至 `2026-12-24` 尚无传统人类同行评议期刊论文发表；（iii）**并未解决整数 $\mathbb{Z}$ 上的二元哥德巴赫猜想（$1+1$）**——即便在完整 Dirichlet GRH 下，圆法例外集仍受限于平方根墙 $E(X) \ll X^{1/2}(\log X)^{O(1)}$，无法突破固定偶数上的 Selberg 奇偶性壁垒。
2. **整数 $\mathbb{Z}$ 方向 2025–2026-12-24 关键进展：** 数值验证的同行评议纪录仍为 $4 \times 10^{18}$（Oliveira e Silva–Herzog–Pardi 2014 `[PR]`）；经典无条件例外集 $E(X)$ 推进至 $O(X^{7/10})$（赵根恒 `arXiv:2511.05631v2` `[PP]`），在一致零点自由半平面/准 RH 下推进至 $X^{7/12+\varepsilon}$（Pintz–Althöfer `arXiv:2610.15559v1`）与 $N^{1/2}(\log N)^{100}$（李汇熙–刘志新 `arXiv:2610.26756v1`）；全局 $1+2$ 覆盖全部偶数 $N \ge 4$（李子宇–沈梓昊 `arXiv:2612.02559v2` `[PP][LEAN-COND]`）；$(1+\alpha)$ 筛法桥梁从 $1.9 \to 1.745928 \to 1.699998$（显式阈值）$\to 1.69977 \to 1.664$（无条件）乃至条件 $1.18$；Chen 常数推进至 $1.98819\,C(N) = 0.9941 \times 2C(N)$（王建召–朱韬宇–宋希丹 `arXiv:2612.04863v1`）；Linnik $2$ 的幂次逼近推进至无条件 $K=6$（李汇熙–刘志新 `arXiv:2610.15784v1`）与 Dirichlet GRH 下 Lean 4 机检 $K=3$（韩奥林 `hexagon:2612.06076v2`）；小余因子哥德巴赫 $2n=p+aq$ 突破奇偶性壁垒并推进至对数幂余因子 $K=14$（`zenodo:25208409` 及本仓库 `release_nap_odd_q_downward` Waves S24–S25）；素数有界间隔推进至 $H_1 \le 176$（`arXiv:2612.03693v1`）/ $156$（`hexagon:2612.03065v1`）；等差数列分布水平推进至素数 $5/8-\varepsilon$（Pascadi `arXiv:2505.00653v2`）与半素数 $6/11-\varepsilon$（Rakhmonov `arXiv:2612.33502v1`）；固定平移的 Möbius/Chowla 相关性取得突破（吕广世–王志伟–吴杰、Lichtman、Hughes、郭纪洲、洪子威），但均未能跨越固定偶数反射 $N-p$ 上的粗余因子奇偶性墙。
3. **有限域 $\mathbb{F}_q[T]$ 方向的全面突破与本仓库定位：** 在 1991 年 Effinger–Hayes 完结三元情形、2022–2024 年 Sawin–Shusterman 与 Sawin 建立大 $q$ 几何框架后，2026 年 11–12 月固定域阈值从 $q > 10^{200}$（Gou–Wang–Xu）一路压缩至**所有固定有限域 $q = p^a \ge 2$**。本仓库旗舰论文 **Du–Shen–Wang `v0.6.0`**（[`hexagon:2612.03481v2`](https://hexagonmath.org/abs/2612.03481v2) 公开版 / 提交回执 `v4`，Zenodo [`10.5281/zenodo.25573704`](https://doi.org/10.5281/zenodo.25573704)）无条件证明了**每一个固定有限域 $\mathbb{F}_q$ 上孪生素数与二元哥德巴赫猜想的一致存在性**，并在所有 $q=2^a, 3^a$、$q=625$ 及所有奇素数幂 $q \ge 1087$ 上给出精确 $1+o_q(1)$ 渐近公式，在其余 $189$ 个小奇域上达到 $E(q) \le 0.00389$（$E(5^a) \le 0.000206$，$E(7^a) \le 0.000543$），且定理 1.1 的全部四个部分已在 Lean 4.36.0 中通过无条件全量内核验证（`2,224` 模块、`77,539` 声明）。

---

## 1. Epistemic Calibration, Identifier Discipline & the November 2026 RH/GRH Shift

### 1.1 Verification Tier Taxonomy

Every result in this benchmark ledger carries explicit provenance tags so peer-reviewed theorems, machine-checked formal proofs, unrefereed preprints, and finite numerical certificates are never conflated:

| Tag | Meaning & Strict Scope |
|---|---|
| **`[PR]`** | Published, peer-reviewed journal article or scholarly monograph. |
| **`[LEAN-UNCOND]`** | Machine-checked Lean 4 proof compiling with zero `sorry`/`admit`/`native_decide`, zero external analytic axioms, and kernel dependencies strictly within `{propext, Classical.choice, Quot.sound}` (or empty `[]` for pure arithmetic certificates). |
| **`[LEAN-COND]`** | Machine-checked Lean 4 proof establishing a verified conditional implication or reduction from explicitly stated external hypotheses (e.g., Dirichlet GRH, Sawin progression estimates, or declared analytic axioms). |
| **`[PP]`** | Unrefereed preprint (`arXiv:`, `hexagon:`, `zenodo:`, or public working manuscript) with a written proof; traditional journal peer review pending. |
| **`[PY-CERT]`** | Accompanied by standalone zero-float exact rational/algebraic Python verification script(s) certifying finite identities, interval enclosures, or LP bounds (finite checks alone do not establish asymptotic theorems). |
| **`[UNVER]`** | Informal, unreviewed, or unverified computational claim (recorded only for audit completeness; never counted as an official benchmark). |

### 1.2 Identifier Discipline & Live-Verified Citation Traps

Platform prefixes are always written explicitly—journal DOIs, `arXiv:`, `hexagon:` (`hexagonmath.org`), and `zenodo:` (`10.5281/zenodo.*`)—and never conflated:

- **Hexagon vs. arXiv ID collision:** `hexagon:2610.00350v1` (Brice Pouly, *Reflected sign patterns of the Liouville function at every large total*, mirrored at [`zenodo:22959603`](https://doi.org/10.5281/zenodo.22959603)) is unrelated to `arXiv:2610.00350` (a neural-network paper).
- **Hallucinated Zenodo DOI for Global $1+2$:** Secondary web indexes erroneously associate `10.5281/zenodo.25561691` (an unrelated EEG software deposit) with Li–Shen's *The global $1+2$ Goldbach conjecture* ([`arXiv:2612.02559v2`](https://arxiv.org/abs/2612.02559v2)). The true Zenodo archive is [`10.5281/zenodo.25186663`](https://doi.org/10.5281/zenodo.25186663) (`v2`, Concept DOI [`10.5281/zenodo.24603387`](https://doi.org/10.5281/zenodo.24603387)).
- **Hexagon public versions vs. submission receipts for `2612.03481`:** Pre-publication drafts paused/returned for revisions incremented internal receipts (`v1` 20 pp., `v2` 38 pp.) without creating public versions; thus public [`hexagon:2612.03481v1`](https://hexagonmath.org/abs/2612.03481v1) (`2026-12-20`, 53 pp.) corresponds to receipt `v3`, and public [`hexagon:2612.03481v2`](https://hexagonmath.org/abs/2612.03481v2) (`2026-12-23`, 55 pp.) corresponds to receipt `v4` (= GitHub release `v0.6.0`, Zenodo [`10.5281/zenodo.25573704`](https://doi.org/10.5281/zenodo.25573704)).

### 1.3 The November 2026 RH / Dirichlet GRH Shift (Levent Alpöge)

On **2026-11-20**, **Levent Alpöge** (with Anthropic's Claude) released a Lean 4 formal proof of both the classical **Riemann Hypothesis (RH)** and the **Generalized Riemann Hypothesis for Dirichlet $L$-functions (Dirichlet GRH)** ($\approx 17.4\text{M}$ lines across $175{,}187$ modules; a compressed $\approx 300{,}000$-line version was released by Luke Sernau on **2026-11-25**). On **2026-11-21**, the **Lean FRO**, the **Mathlib Initiative**, and independent replays (including MIT checks and alternative type-checkers `nanoda`, `con-leche`, `con-ron`) confirmed full compilation, standard-axiom-only soundness, and statement faithfulness against Mathlib definitions.

**Three non-negotiable calibration boundaries enforced throughout this survey:**
1. **$\mathrm{GL}(1)$ scope only:** Alpöge's formalization covers classical $\zeta(s)$ and Dirichlet $L$-functions $L(s, \chi)$. It does **not** prove general Hecke, Dedekind, or automorphic $\mathrm{GL}_n$ GRH, the Elliott–Halberstam Conjecture, or the Ratios Conjectures.
2. **Traditional peer review pending:** As of `2026-12-24`, no human-refereed journal exposition of the proof has yet been published; results importing it are tagged `[LEAN-COND]` (on Dirichlet GRH) alongside an explicit note on the Alpöge Lean release rather than `[PR]`.
3. **Binary Goldbach ($1+1$) on $\mathbb{Z}$ remains OPEN:** Even under full Dirichlet GRH, the circle method stalls at $E(X) \ll X^{1/2}(\log X)^{O(1)}$ and cannot eliminate a fixed even exception $N$, while sieve and determinant-moment attacks remain blocked by the Selberg parity barrier and diagonal collapse at fixed reflections $N - p$.

---

### 1.4 Master Executive Summary Table (as of `2026-12-24`)

| Branch | Classical Unconditional Record (Zero RH/GRH Input) | Post-Alpöge (Dirichlet GRH) / Current `2026-12-24` SOTA | Full Conjecture Status |
|---|---|---|---|
| **Binary Goldbach ($1+1$ on $\mathbb{Z}$), Computation** | Verified to **$4 \times 10^{18}$** (Oliveira e Silva–Herzog–Pardi 2014 `[PR]`) | Unchanged: $4 \times 10^{18}$ remains the sole peer-reviewed hard limit | **OPEN** |
| **Binary Goldbach ($1+1$ on $\mathbb{Z}$), Exceptional Set $E(X)$** | $O(X^{0.879})$ (Lu 2010 `[PR]`); $X^{0.72}$ (Pintz `arXiv:1804.09084v2` `[PP]`); **$O(X^{7/10})$ ineffective** (Zhao `arXiv:2511.05631v2` `[PP]`) | $X^{7/12+\varepsilon}$ on any uniform $H_{\theta_0}$ (Pintz–Althöfer `arXiv:2610.15559v1` `[PP]`); **$N^{1/2}(\log N)^{100}$** on $Q_\Theta$ ($\Theta < 11/12$, Li–Liu `arXiv:2610.26756v1` `[PP]`); **$X^{1/2}(\log X)^3$** under RH (KPP 1993–95 `[PR]` + Alpöge `[LEAN-UNCOND]`/`[PP]`); unrefereed Hexagon sub-square-root claims down to $Y^{573/5000}$ (Wroński `hexagon:2612.05348v2` `[PP][LEAN-COND]`, see §2.2B) | **OPEN** ($E(X) = 0$ unreached) |
| **Ternary Goldbach ($1+1+1$ on $\mathbb{Z}$)** | **PROVED** for all odd $n > 5$ (Helfgott 2012–15; Helfgott–Platt to $8.875 \times 10^{30}$) | **SOLVED** (every even $n \ge 4$ is a sum of $\le 4$ primes; Schnirelmann $S \le 4$) | **PROVED** |
| **Chen's Theorem ($p + P_2$) & $(1+\alpha)$ on $\mathbb{Z}$** | Constant: $1.798\,C(N)$ ($0.899 \times 2C(N)$, Wu 2008 `[PR]`) $\to$ $1.9728\,C(N)$ (R. Li `[PP]`) $\to$ **$1.98819\,C(N)$** ($0.9941 \times 2C(N)$, Wang–Zhu–Song `arXiv:2612.04863v1` `[PP]`). Explicit: $N > e^{e^{32.7}}$ (BJS 2024 `[PR]`). Bridge: **$(1+1.699998)$** explicit (Guo et al. `arXiv:2612.04463v1` `[PP]`), **$(1+1.69977)$** (`zenodo:25366118`), **$(1+1.664)$** (B. Liu `hexagon:2612.05999v1` `[PP]`) | **Global $1+2$ for ALL even $N \ge 4$** (Li–Shen `arXiv:2612.02559v2` `[PP][LEAN-COND]` + Dirichlet GRH) and global **$(1+1.9996)$** (`arXiv:2612.04463v1`); conditional **$(1+1.18)$** at AP level $0.845$ (Bado `hexagon:2612.06464v1` `[PP]`) | $P_2 \to P_1$ ($\alpha = 1$) **OPEN** |
| **Linnik–Goldbach ($p_1 + p_2 + \sum_{i=1}^K 2^{\nu_i}$ on $\mathbb{Z}$)** | **$K = 8$** (Pintz–Ruzsa 2020 `[PR]`); **$K = 6$** (Li–Liu `arXiv:2610.15784v1` `[PP]`) | **$K = 3$** distinct odd primes + 3 distinct powers of $2$ (Aolin Han `hexagon:2612.06076v2` `[PP][LEAN-COND]` under Dirichlet GRH); explicit $K=4$ for $N \ge 2e^{4\times 10^7}$ (Aquila `hexagon:2612.00021v1` `[PP]`) | $K = 0$ **OPEN** |
| **Small-Cofactor Goldbach ($2n = p + aq$ on $\mathbb{Z}$)** | Unconditional fixed-shift parity break $\sum_{p \le x}\mu(p+2) = o(\pi(x))$ (Lü–Wang–Wu `arXiv:2610.20242v2` `[PP]`) | Sub-exp $a \le \exp(2K(\log 2n)^{1/5})$ (Xu `zenodo:25208409` `[PP][LEAN-COND]` under Dirichlet GRH); **polylog $a \le (\log N)^{C_{\mathrm{tot}}}$** at **$K = 14$**, $C_{\mathrm{tot}} = 290{,}547{,}392$ (Waves S24–S25 `[PP]`, unconditional over $\mathbb{F}_q[T]$ via Weil RH) | $a = 1$ ($K = 0$) **BLOCKED** ($K \le 2$ hard no-go) |
| **Bounded Prime Gaps & AP Level $\theta$ on $\mathbb{Z}$** | $H_1 \le 246$ (Polymath8b 2014 `[PR]`) $\to$ **$H_1 \le 176$** (Song–Yue `arXiv:2612.03693v1` `[PP]`) $\to$ **$H_1 \le 156$** (`hexagon:2612.03065v1` `[PP]`). AP level: **$\theta = 5/8 - \varepsilon$** primes & smooths (Pascadi `arXiv:2505.00653v2` `[PP]`); **$\theta = 6/11 - \varepsilon$** balanced semiprimes (Rakhmonov `arXiv:2612.33502v1` `[PP]`) | Same (EH $\theta = 1 - \varepsilon$ and twin primes $H_1 = 2$ remain open even under GRH) | $H_1 = 2$, EH **OPEN** |
| **Two-Point Chowla & Shifted-Prime Möbius on $\mathbb{Z}$** | Log 2-pt growing shifts $h \le \exp(L^\eta)$ (Guo `arXiv:2608.23500v5` `[PP]`); unweighted $\sum_{n\le X}\mu(n)\mu(n+1) \ll_\varepsilon X(\log X)^{-1+\varepsilon}$ and $\sum_{p\le X}\mu(p+2) \ll_\varepsilon \pi(X)(\log X)^{-1/2+\varepsilon}$ (Lichtman `arXiv:2611.28392v1` `[PP]`); arbitrary 1-bounded $f(ap+\nu)$ vs. Cramér (Hughes `arXiv:2612.15815v1` `[PP][LEAN-COND]`); ternary Möbius $H/\log\log\log N \to \infty$ (Hong `arXiv:2612.32741v1` `[PP]`) | Conductor traces removed in Guo (`2608.23500v5`); $S_\mu(N,N) \ll_\varepsilon N^{7/4+\varepsilon}$ (Hong `2612.32741v1`); Corrádi–Kátai $\sum_{n<N}\lambda(n)\lambda(N-n) = o(N)$ formalized in Lean 4 (`hexagon:2612.01196v3`, `arXiv:2612.38135v1`) | Rough reflected $\mu(N-p)$ ($P^-(N-p) > N^\eta$) **OPEN** |
| **Ternary Goldbach over $\mathbb{F}_q[T]$** | **PROVED** for all odd monic $\deg \ge 2$ over every $\mathbb{F}_q$ except $T^2 + a$ ($q$ even) (Effinger–Hayes 1991 `[PR]`) | **SOLVED** | **PROVED** |
| **Binary Goldbach & Twin Primes over $\mathbb{F}_q[T]$ (Fixed $q$, Large $n$)** | **UNIFORM EXISTENCE PROVED** for **every fixed $q = p^a \ge 2$**; **EXACT $1 + o_q(1)$** for all $q = 2^a$, all $q = 3^a$, all odd $q \ge 1087$, and $q = 625$; $E(q) \le 0.00389$ on remaining $189$ odd fields ($E(5^a) \le 0.000206$, $E(7^a) \le 0.000543$) (Du–Shen–Wang `hexagon:2612.03481v2` / `v0.6.0` `[PP][PY-CERT][LEAN-UNCOND]`, 100% unconditional via Weil RH 1948) | Same (already 100% unconditional over $\mathbb{F}_q[T]$; working draft `QSSXHH` sharpens to $0.002154$ Zero-Paper-17 and $q \ge 709$ via unrefereed Paper 17 `[PP][PY-CERT]`) | **EXISTENCE SOLVED**; exact $E(q) = 0$ open on $189$ small odd fields ($133$ with Paper 17) |

---

## 2. Binary Goldbach on $\mathbb{Z}$: Computation, Exceptional Sets & Averages

### 2.1 Computational Verification Records

Let $G(2n) := \#\{(p_1, p_2) \in \mathbb{P}^2 : p_1 \le p_2,\; p_1 + p_2 = 2n\}$.

| Year | Authors / Project | Verified Limit | Tier & Primary Citation | Notes |
|---:|---|---:|---|---|
| 1998 | J.-M. Deshouillers, H. J. J. te Riele, Y. Saouter | $1 \times 10^{14}$ | `[PR]` *ANTS III*, LNCS **1423** (1998) | Extended shortly after to $4 \times 10^{14}$ |
| 2000 | J. Richstein | $4 \times 10^{14}$ | `[PR]` *Math. Comp.* **70** (2001), 1745–1749 | Also computed minimal Goldbach partitions |
| **2014** | **T. Oliveira e Silva, S. Herzog, S. Pardi** | **$4 \times 10^{18}$** | `[PR]` *Math. Comp.* **83** (2014), no. 288, 2033–2060 (completed Apr 2012) | **Current definitive peer-reviewed benchmark.** Double-checked segmented sieves for all even $4 \le 2n \le 4 \times 10^{18}$; directly underpins Helfgott–Platt (2013) and Global $1+2$ (`arXiv:2612.02559v2`) |
| 2025 | *Gridbach* (browser-grid exercise) | $\approx 4 \times 10^{18} + 7 \times 10^{13}$ | `[UNVER]` informal web project (early 2025) | Small proof-of-concept distributed sweep; not independently double-checked or peer-reviewed |

**Audit verdict (`2026-12-24`):** No peer-reviewed or independently audited exhaustive verification has surpassed **$4 \times 10^{18}$**.

---

### 2.2 Exceptional Set $E(X)$ Progression

Define $E(X) := \#\{4 \le 2n \le X : 2n \ne p_1 + p_2 \text{ for all } p_1, p_2 \in \mathbb{P}\}$.

#### A. Classical Unconditional Progression (Zero RH/GRH or Zero-Free Half-Plane Input)

| Year | Authors | Upper Bound on $E(X)$ | Tier & Reference | Key Innovation |
|---:|---|---|---|---|
| 1937–38 | J. G. van der Corput; N. G. Chudakov; T. Estermann | $O_A(X (\log X)^{-A})$ ($\forall A > 0$) | `[PR]` *Acta Arith.* **2** (1937); *Dokl.* (1938); *Proc. LMS* **44** (1938) | Circle method + Siegel–Walfisz theorem |
| 1972 | R. C. Vaughan | $O(X \exp(-c\sqrt{\log X}))$ | `[PR]` *Acta Arith.* **22** (1972), 21–48 | Explicit zero-free region + major-arc saving |
| 1975 | H. L. Montgomery, R. C. Vaughan | $O(X^{1-\delta})$ ($\exists \delta > 0$) | `[PR]` *Acta Arith.* **27** (1975), 353–370 | First power saving via Gallagher's mean-value theorem + Deuring–Heilbronn Siegel-zero handling |
| 1980 | J.-R. Chen, C.-D. Pan | $O(X^{0.99})$ | `[PR]` *Sci. Sinica* **23** (1980), 416–430 | First explicit exponent $< 1$ |
| 1983 | J.-R. Chen | $O(X^{0.96})$ | `[PR]` *Sci. Sinica Ser. A* **26** (1983), 714–731 | Sharpened zero-density and Deuring–Heilbronn constants |
| 1989 | J.-R. Chen, J.-M. Liu | $O(X^{0.95})$ | `[PR]` *Chinese Quart. J. Math.* **4** (1989), 1–15 | Exceptional set of Goldbach numbers (III) |
| 1999 | H. Li (Hongze Li) | $O(X^{0.921})$ | `[PR]` *Acta Arith.* **92** (2000) | Log-free zero-density & major-arc optimization |
| 2000 | H. Li (Hongze Li) | $O(X^{0.914})$ | `[PR]` *Acta Arith.* **96** (2000), 369–379 | Improved Gallagher–Linnik density constants |
| **2010** | **W. C. Lu (Wen Chao Lu)** | **$O(X^{0.879})$** | `[PR]` *J. Number Theory* **130** (2010), 2359–2392 | **Best peer-reviewed classical unconditional bound** |
| 2018 / 2023 | J. Pintz | $E(X) < X^{0.72}$ | `[PP]` [`arXiv:1804.09084v2`](https://arxiv.org/abs/1804.09084v2) (Part I `[PR]` *Acta Arith.* **210** (2023), 53–94) | New explicit formula for major arcs in Goldbach/twin primes |
| **2025–26** | **Genheng Zhao** | **$E(X) = O(X^{7/10})$** *(ineffective)* | `[PP]` [`arXiv:2511.05631v2`](https://arxiv.org/abs/2511.05631v2) (pub `2025-11-07`, v2 `2026-01-23`) | **Best classical pre-half-plane arXiv bound** (improves Pintz's $0.72$ and v1's $0.709$; also proves Linnik's constant $P(q) = O(q^5)$) |

#### B. Zero-Free Half-Planes, Quasi-RH, Dirichlet GRH & Late-2026 Frontier

| Date | Authors | Stated Hypothesis | Bound on $E(X)$ | Tier & Primary Reference |
|---|---|---|---|---|
| 1924 | G. H. Hardy, J. E. Littlewood | GRH | $O_\varepsilon(X^{1/2 + \varepsilon})$ | `[PR]` *Acta Math.* **44** (1923/24), Partitio Numerorum V |
| 1992 | D. A. Goldston | RH (for $\zeta(s)$) | $O(X^{1/2}(\log X)^4)$ | `[PR]` *Proc. Amalfi Conf. Analytic Number Theory* (1992), 115–155 |
| **1993 / 1995** | **J. Kaczorowski, A. Perelli, J. Pintz** | **RH** *(promoted by Alpöge Nov 2026 Lean RH, pending refereeing)* | **$O(X^{1/2}(\log X)^3)$** | `[PR]` *Monatsh. Math.* **116** (1993), 275–282; Corrigendum **119** (1995), 215–216 |
| 1996 | A. Languasco, A. Perelli | RH + Pair Correlation Hypothesis | $O(X^{1/2}(\log X)^{2+\varepsilon})$ / sparse regimes | `[PR]` *Mathematika* **43** (1996), 349–361 |
| **2026-10-11** | **J. Pintz, I. Althöfer** | Uniform zero-free half-plane $H_{\theta_0}$ ($\frac{1}{2} \le \theta_0 < 1$) for Dirichlet $L$-functions | **$O_{\theta_0,\varepsilon}(X^{7/12 + \varepsilon})$** ($7/12 \approx 0.5833$); and for $\theta \in [\frac{1}{2}, \frac{2}{3}]$, $O_{\theta,\varepsilon}(X^{g(\theta)+\varepsilon})$ with $g(\theta) = \frac{\theta(5-4\theta)}{2(2-\theta)}$ | `[PP]` [`arXiv:2610.15559v1`](https://arxiv.org/abs/2610.15559v1). Combines Pintz's major-arc explicit formula + Maynard–Pandey–Radziwiłł's $N^{19/24+o(1)}$ prime exponential sum ([`arXiv:2608.14777v1`](https://arxiv.org/abs/2608.14777v1)). Note $g(2/3) = 7/12$, $g(1/2) = 1/2$. |
| **2026-10-19** | **Huixi Li, Zhixin Liu** | Quasi-RH $(Q_\Theta)$ for all primitive Dirichlet $L$-functions for any fixed $\frac{1}{2} \le \Theta < \frac{11}{12}$ | **$E_\pm(N) \ll_\Theta N^{1/2}(\log N)^{100}$** (via minor-arc fourth moment $\int_{\mathfrak{m}(X^\kappa)} |S_w(\alpha)|^4\,d\alpha \ll X^{5/2}(\log X)^{100}$) | `[PP]` [`arXiv:2610.26756v1`](https://arxiv.org/abs/2610.26756v1). Matches the square-root exponent $1/2$ using any $\Theta < 11/12$ (including uniform $7/8$ and Dirichlet GRH $\Theta = 1/2$), superseding `2610.15559v1`'s $7/12 + \varepsilon$. |
| 2026-10 / 11 | A. Perelli, J. Pintz; I. Althöfer, D. Chen, A. Perelli, J. Pintz | Uniform $7/8$ zero-free half-plane + MPR (`2608.14777v1`) / Li–Liu $L^4$ (`2610.26756v1`) | Polynomial slices $2\phi(n)$ ($\deg \phi = k \ge 2$): $E_2(N) \ll_\varepsilon N^{19/24+\varepsilon}$ on squares $\to$ **$E_{k,\phi}(N) \ll_{\phi,\varepsilon} N^{\alpha_k+\varepsilon}$** ($\alpha_2 = \frac{1}{2}$, $\alpha_3 = \frac{5}{8}$, $\alpha_4 = \frac{3}{4}$, $\alpha_k = 1 - \frac{1}{k+1}$ for $k > 4$) | `[PP]` [`arXiv:2610.29470v1`](https://arxiv.org/abs/2610.29470v1) (`2026-10-21`) & [`arXiv:2611.09386v1`](https://arxiv.org/abs/2611.09386v1) (`2026-11-06`) |
| 2026-11 / 12 | W. Aquila; T. Zhou et al.; A. D. Droll; Y. Wang | Dirichlet GRH + additive-energy / mean-square refinements *(unrefereed Hexagon cluster)* | Aquila: $O_\beta(\sqrt{X}\exp(-(\log X)^\beta))$ ($\beta < 1/4$); Zhou et al.: $O_\varepsilon(X^{3/8+\varepsilon})$; Droll: $O_\theta(X^\theta)$ ($\theta > \frac{29}{225} \approx 0.1289$); Y. Wang: exact endpoints $t = \frac{29}{225}$ (Lean 4) & $\frac{3087}{25000} = 0.12348$ (exact rational certs) | `[PP]` [`hexagon:2611.01316v2`](https://hexagonmath.org/abs/2611.01316v2), [`hexagon:2612.01454v1`](https://hexagonmath.org/abs/2612.01454v1) (`[LEAN-COND]`), [`hexagon:2611.01394v1`](https://hexagonmath.org/abs/2611.01394v1), [`hexagon:2612.00686v1`](https://hexagonmath.org/abs/2612.00686v1) (`[PY-CERT]`) |
| **2026-12-22** | **Michał Wroński** *(NASK / WAT Warsaw)* | **Exact verification boundary:** Written classical manuscript (155 pp., Hexagon provenance `no-human-author-claimed / none`) claims unconditional $E(Y) \ll Y^{573/5000}$ via Kuznetsov 6th moment + signed-kernel / 144,123-type signed sum + exact finite computation. **Lean 4.33.1 archive ([`zenodo:25532941`](https://doi.org/10.5281/zenodo.25532941), Concept `25476576`) proves ONLY a conditional implication from 3 explicit unformalized analytic hypotheses** at $573/5000$ (v1 formalized the $0.1169$ transfer). | **$E(Y) \ll Y^{573/5000} = Y^{0.1146}$** (superseding `v1` Dec 21 $0.1169$ and precursor [`hexagon:2612.04011v1`](https://hexagonmath.org/abs/2612.04011v1) Dec 18 $Y^{24560999/200000000} \approx Y^{0.1228}$); `v2` adds Theorem 1A (few ordered reps by distinct primes $> \rho n$) | `[PP][LEAN-COND]` [`hexagon:2612.05348v2`](https://hexagonmath.org/abs/2612.05348v2) (`2026-12-22`). **Unrefereed; treat strictly as preprint/conditional Lean reduction pending independent audit of the 3 unformalized analytic inputs.** |

---

### 2.3 Average, Smoothed, Short-Interval & Density Binary Goldbach Benchmarks

Let $\psi_2(n) := \sum_{m + m' = n} \Lambda(m)\Lambda(m')$ and $G(N) := \sum_{n \le N} \psi_2(n)$.

| Topic | Authors & Date | Quantitative Benchmark | Tier & Reference |
|---|---|---|---|
| **Fujii Explicit Formula & Average Error (RH)** | A. Fujii (1991) $\to$ G. Bhowmik, J.-C. Schlage-Puchta (2010) $\to$ **A. Languasco, A. Zaccagnini (2012)** / D. A. Goldston, L. Yang (2017) | Under RH: $G(N) = \frac{1}{2}N^2 - 2\sum_\rho \frac{N^{\rho+1}}{\rho(\rho+1)} + O(N \log^3 N)$ (sharpened from $(N\log N)^{4/3}$ and $N\log^5 N$; lower bound $\Omega(N\log\log N)$) | `[PR]` *J. Number Theory* **130** (2010), **132** (2012), 3016–3028; [`arXiv:1601.06902`](https://arxiv.org/abs/1601.06902) |
| **Smoothed & Explicit Averages** | D. A. Goldston, A. I. Suriajaya (2023); G. Bhowmik, A.-M. Ernvall-Hytönen, N. Palojärvi (2024/25); G. Bhowmik, L. Grimmelt (2026) | Exact smoothed average formulas linking Goldbach oscillations to zeta zeros and zero-free regions; explicit major-arc formula consolidating Pintz's machinery | `[PR]`/`[PP]` [`arXiv:2306.04807v1`](https://arxiv.org/abs/2306.04807v1), [`arXiv:2411.00323v2`](https://arxiv.org/abs/2411.00323v2), [`arXiv:2607.27282v2`](https://arxiv.org/abs/2607.27282v2) |
| **Goldbach Gaps under RH** | A. Chirre, M. V. Hagen (`2025-12-29`); S. Hubbard (`2026-12-22`) | Under RH, $(x, x + C\log^2 x]$ contains a Goldbach number for every $x \ge 2$ with $C = 123$ (Chirre–Hagen, slashing $9696$) and $C = 2.19$ for $x \ge 4$ (Hubbard) | `[PP]` [`arXiv:2512.23534v1`](https://arxiv.org/abs/2512.23534v1); [`hexagon:2612.06118v1`](https://hexagonmath.org/abs/2612.06118v1) |
| **Short-Interval Exceptional Sets** | A. Perelli, J. Pintz (1993); I. A. Shaik (`2026-12-17`) | Unconditional $E(X, H) = o(H)$ for $H = X^{1/3+\varepsilon}$; Shaik gives $G(N; h) \sim \mathfrak{S}(N)h/\log^2 X$ for $h = \lfloor X^\eta\rfloor$ ($0.37 < \eta < 3/4$) with $o(X^{3/4})$ exceptions in $(X, X+X^{3/4}]$ | `[PR]` *JLMS* **47** (1993), 41–49; `[PP]` [`hexagon:2612.03609v1`](https://hexagonmath.org/abs/2612.03609v1) |
| **Density Binary Goldbach** | A. Alsetri, X. Shao (2024) | Sharp local threshold $\delta > 1/2$ in *every* reduced residue class $\implies$ almost all even integers in $A + A$ (global density $1-\varepsilon$ fails) | `[PR]` *Acta Arith.* ([`arXiv:2405.18576v2`](https://arxiv.org/abs/2405.18576v2)) |
| **Two Chen Primes Exceptional Set** | L. Grimmelt, J. Teräväinen (`2025-08` / v2 `2026-07`) | **Unconditional effective power saving:** all but $O(N^{1-\delta})$ integers $m \le N$, $m \equiv 4 \pmod 6$, are sums of two Chen primes | `[PP]` [`arXiv:2508.16400v2`](https://arxiv.org/abs/2508.16400v2) |
| **Goldbach Primes AP Distribution** | M. Akeno (`2026-06` / v2 `2026-12-06`) | For all but $O_A(X(\ln X)^{-A})$ even $N \in (X/2, X]$, $\mathbb{P} \cap (N - \mathbb{P})$ has unconditional AP level $\theta < 1/6$ | `[PP]` [`arXiv:2606.29559v2`](https://arxiv.org/abs/2606.29559v2) |
| **Conditional Pointwise $1+1$ via Ratios Conjecture** | H. Gou, V. Y. Wang, M. W. Xu (`2026-11-13`) | Assuming Dirichlet GRH + uniform Ratios Conjecture $\mathrm{RC}_D(\omega_D)$ ($0 < \omega_D \le 1/2$): $\sum_{m+n=N}\Lambda(m)\Lambda(n) = N\mathfrak{S}(N) + O_\varepsilon(N^{1-\omega_D+\varepsilon})$ for **every** even $N$ | `[PP]` [`arXiv:2611.18825v1`](https://arxiv.org/abs/2611.18825v1) (Thm. 1.1; also all 4 Landau problems) |

---

## 3. Ternary Goldbach, Four Squares of Primes, Schnirelmann & Romanov Benchmarks

### 3.1 Ternary Goldbach Conjecture ($1+1+1$ on $\mathbb{Z}$ — Solved)

**Theorem:** Every odd integer $n > 5$ is the sum of three primes.

| Year | Authors | Result / Explicit Threshold | Tier & Primary Reference |
|---:|---|---|---|
| 1923 | G. H. Hardy, J. E. Littlewood | All sufficiently large odd $n$ under GRH (or $\Re s < \frac{3}{4} - \varepsilon$) | `[PR]` *Acta Math.* **44** (1923), 1–70 |
| **1937** | **I. M. Vinogradov** | **First unconditional proof** for all sufficiently large odd $n \ge N_0$ | `[PR]` *Dokl. Akad. Nauk SSSR* **15** (1937), 291–294 |
| 1956 | K. G. Borozdkin | First explicit unconditional threshold: $N_0 = 3^{3^{15}}$ | `[PR]` *Proc. 3rd All-Union Math. Congr.* (1956) |
| 1989 | J.-R. Chen, T.-Z. Wang | $n > e^{e^{11.503}} \approx 10^{43000}$ unconditionally | `[PR]` *Acta Math. Sinica* **32** (1989), 702–718 |
| 1997 | J.-M. Deshouillers, G. Effinger, H. te Riele, D. Zinoviev | Complete proof for all odd $n > 5$ assuming GRH | `[PR]` *Electron. Res. Announc. AMS* **3** (1997), 99–104 |
| 2002 | M.-C. Liu, T.-Z. Wang | $n > e^{3100} \approx 2 \times 10^{1346}$ unconditionally | `[PR]` *Acta Arith.* **105** (2002), 133–175 |
| **2012–15** | **H. A. Helfgott** (with **D. J. Platt**) | **Complete unconditional proof for ALL odd $n > 5$:** analytic bound $n \ge 10^{27}$ + exhaustive check to $8.875 \times 10^{30}$ (using Oliveira e Silva–Herzog–Pardi's $4 \times 10^{18}$ binary check and Platt's zero verifications) | `[PR]`/`[PP]` [`arXiv:1205.5252`](https://arxiv.org/abs/1205.5252), [`arXiv:1305.2897`](https://arxiv.org/abs/1305.2897), [`arXiv:1312.7748`](https://arxiv.org/abs/1312.7748), [`arXiv:1305.3062`](https://arxiv.org/abs/1305.3062), [`arXiv:1501.05438`](https://arxiv.org/abs/1501.05438) (*Annals of Mathematics Studies* monograph) |

*Recent explicit refinements (2025–2026):* Chirre–Helfgott ([`arXiv:2512.15709v1`](https://arxiv.org/abs/2512.15709v1), `[PP]`) sharpen Beurling–Selberg explicit $\psi(x)-x$ bounds underpinning Helfgott's monograph; Steve Hubbard ([`hexagon:2612.02416v2`](https://hexagonmath.org/abs/2612.02416v2) / [`zenodo:25163290`](https://doi.org/10.5281/zenodo.25163290), `[PP]`) identifies and repairs a minor lemma issue in Helfgott's *Major arcs* Lemma 4.1 for even nontrivial $\chi$ without affecting the theorem; Michael Harm ([`arXiv:2605.19566v1`](https://arxiv.org/abs/2605.19566v1), `[PP]`) bounds the smallest prime $p_3$ in $N = p_1 + p_2 + p_3$ by $N^{4/49}\exp(\log^{2/3+\varepsilon} N)$ unconditionally and $\log^{4+\varepsilon} N$ under GRH.

### 3.2 Waring–Goldbach Breakthrough: Four Squares of Primes (December 2026)

- **Ben Green & Sarah Peluse ([`arXiv:2612.18845v2`](https://arxiv.org/abs/2612.18845v2), pub `2026-12-11`, v2 `2026-12-22`, `[PP]`):** Every sufficiently large integer $N \equiv 4 \pmod{24}$ satisfies $N = p_1^2 + p_2^2 + p_3^2 + p_4^2$ with $\gg N(\log N)^{-C}$ representations—resolving the four-squares-of-primes problem open since Hua (1938). The proof pairs Sanders's quasipolynomial $U^3$ inverse theorem with the late-2026 absence of Siegel zeros (replacing the Siegel model with the Cramér model; v2 also notes the concurrent Hexagon preprint `hexagon:2612.01415v1` by Ding–Li–Liu–Sun–Zhao).

### 3.3 Schnirelmann's Constant $S$ & Romanov's Constant $d$

| Family | Milestone Progression | Current Benchmark | Tier & Reference |
|---|---|---|---|
| **Schnirelmann's Constant $S$** (max primes for all $n \ge 2$) | Schnirelmann 1930/33 ($\approx 8\times 10^5$) $\to$ Vaughan 1977 ($\le 27$) $\to$ Riesel–Vaughan 1983 ($\le 19$) $\to$ Ramaré 1995 ($\le 7$; even $\le 6$) $\to$ Kaniecki 1995 ($\le 6$ RH) $\to$ Tao 2012/14 ($\le 6$ uncond.; odd $\le 5$) | **$S \le 4$ unconditionally** (every odd $n > 5$ is $\le 3$ primes; every even $n \ge 4$ is $\le 4$ primes; binary Goldbach $\iff S = 3$) | `[PR]`/`[PP]` Helfgott [`arXiv:1312.7748`](https://arxiv.org/abs/1312.7748); Tao *Math. Comp.* **83** (2014) |
| **Romanov's Constant** ($d = \liminf \frac{1}{X}\#\{n \le X : n = p + 2^k\}$) | Romanov 1934 ($\underline{d} > 0$) $\to$ Chen–Sun 2004 ($\ge 0.0868$) $\to$ Habsieger–Roblot 2006 ($\ge 0.0933$, **$\overline{d} \le 0.490941$**) $\to$ Pintz 2006 ($\ge 0.093626$) | **$\underline{d} \ge 0.107648$** (lower) and **$\overline{d} \le 0.490941$** (upper; Romani heuristic $d \approx 0.434$) | `[PR]` Elsholtz–Schlage-Puchta *Math. Z.* **290** (2018), 631–648; Habsieger–Roblot *JNT* **118** (2006) |

---

## 4. Almost-Prime, $(1+\alpha)$, Linnik & Small-Cofactor Approximations on $\mathbb{Z}$

### 4.1 Chen's Theorem ($N = p + P_2$): Exact Constant Normalization, Global $1+2$ & Restricted Variants

#### Normalization Convention (Explicit Disambiguation)

Define the singular-series product **without** the leading factor of $2$:
$$C(N) \;:=\; \prod_{p > 2}\left(1 - \frac{1}{(p-1)^2}\right) \prod_{\substack{p \mid N \\ p > 2}} \frac{p - 1}{p - 2}, \qquad H_N \;:=\; C(N)\frac{N}{(\log N)^2}.$$
Under this normalization, the Hardy–Littlewood conjecture for binary Goldbach ($1+1$) predicts
$$D_{1,1}(N) \;\sim\; 2\,C(N)\frac{N}{(\log N)^2} \;=\; 2\,H_N.$$
Because older Chen-sieve papers (e.g., Chen 1973, Wu 2008) absorb the factor of $2$ into their singular series while 2024–2026 papers (`arXiv:2405.05727v4`, `arXiv:2612.04863v1`) normalize by $C(N)$ (i.e. $H_N$), **both** quantities are reported side by side below: the $C(N)$-normalized constant $c$ in $D_{1,2}(N) \ge c\,C(N)\frac{N}{(\log N)^2}$ and the equivalent Hardy–Littlewood fraction $c_{\mathrm{HL}} = c/2$ (fraction of $2C(N)\frac{N}{(\log N)^2}$). *(Recall that unrestricted $D_{1,2}(N)$ grows like $2C(N)\frac{N\log\log N}{(\log N)^2}$; Chen-type sieves restrict small prime factors of $P_2$ and measure $c$ against the $1+1$ benchmark $2C(N)$.)*

#### A. Progression of Chen's Lower-Bound Constant

| Year | Authors | $C(N)$-Normalized $c$ | HL Fraction $c/2$ (of $2C(N)$) | Tier & Primary Reference |
|---:|---|---:|---:|---|
| 1966 / 1973 | J.-R. Chen | $1.34$ | $0.67$ | `[PR]` *Kexue Tongbao* (1966); *Sci. Sinica* **16** (1973), 157–176 |
| 1974 | H. Halberstam, H.-E. Richert | $1.378$ / $1.5088$ | $0.689$ / $0.7544$ | `[PR]` *Sieve Methods* (Academic Press, 1974) |
| 1978 | J.-R. Chen | $1.62$ | $0.81$ | `[PR]` *Sci. Sinica* **21** (1978), 421–430 |
| 2002 | Y.-C. Cai, M.-G. Lu | $1.657$ | $0.8285$ | `[PR]` *Acta Math. Sinica* (Engl. Ser.) **18** (2002) |
| 2004 | J. Wu (Jie Wu) | $1.672$ | $0.836$ | `[PR]` *Acta Arith.* **114** (2004), 215–273 |
| 2008 | Y.-C. Cai | $1.734$ | $0.867$ | `[PR]` *Acta Arith.* **133** (2008) |
| **2008** | **J. Wu (Jie Wu)** | **$1.798$** | **$0.899$** | `[PR]` *Acta Arith.* **131** (2008), 367–387. **Best peer-reviewed constant.** |
| **2024–25** | **Runbo Li** | **$1.9728$** | **$0.9864$** | `[PP]` [`arXiv:2405.05727v4`](https://arxiv.org/abs/2405.05727v4) (v4 `2025-05-31`; Chen double sieve + Harman sieve + $>1/2$ AP levels) |
| **2026-12** | **Jianzhao Wang, Taoyu Zhu, Xidan Song** | **$1.98819$** | **$0.9941$** | `[PP][LEAN-COND]` [`arXiv:2612.04863v1`](https://arxiv.org/abs/2612.04863v1) (`2026-12-03`; quadratic Chen weight + 4-mark Buchstab; Lean 4 verified relative to analytic inputs; $0.59\%$ below $2C(N)$) |

#### B. Explicit Thresholds, Global $1+2$ & Restricted-Prime Chen Theorems

| Date | Authors | Result / Explicit Threshold | Tier & Primary Reference |
|---|---|---|---|
| 2015 | T. Yamada | Unconditional explicit Chen: $N > \exp(\exp(36))$ | `[PP]` [`arXiv:1511.03409`](https://arxiv.org/abs/1511.03409) |
| **2022 / 2024** | **M. Bordignon, D. R. Johnston, V. Starichkova** | **Best peer-reviewed unconditional explicit Chen:** $N > \exp(\exp(32.7))$ (GRH: $\exp(\exp(14))$) | `[PR]` *Int. J. Number Theory* (2024), [`arXiv:2207.09452v6`](https://arxiv.org/abs/2207.09452v6) |
| 2026-12-05 | W. Aquila | Unconditional all-even $N \ge 4$: every even $N > 2$ is $p + P_{18}$ (improving Johnston–Starichkova's $395$) | `[PP]` [`hexagon:2611.00415v2`](https://hexagonmath.org/abs/2611.00415v2) |
| **2026-12-11** | **Wren Aquila** | **Chen's theorem with small prime $p < N^{0.915}$:** Every sufficiently large even $N$ has $\gg N^{0.915}/(\log N)^2$ representations $N = p + P_2$ with **$p < N^{0.915}$** and **$P_2$ squarefree with all prime factors $\ge N^{0.093}$**, uniform in subintervals & residue classes (signed sieve remainder at $Y^{0.513}$). Companion midpoint window $H = x^{0.955285}$, factors $\ge x^{0.0937}$ (`2612.01320v1`). | `[PP]` [`hexagon:2612.01170v1`](https://hexagonmath.org/abs/2612.01170v1) & [`hexagon:2612.01320v1`](https://hexagonmath.org/abs/2612.01320v1) |
| **2026-12-14** | **Nero Ziyu Li, Zihao Shen** | **Global $1+2$ Goldbach for EVERY even integer $N \ge 4$:** $N = p + q$ or $N = p + qr$ ($q < r$ primes), with Lean 4 formalization relying on Dirichlet GRH (importing Alpöge's Nov 2026 Lean proof) + Oliveira e Silva–Herzog–Pardi's verification $< 4 \times 10^{18}$. Also reported as Theorem 2 of *Our Goldbach* ([`arXiv:2612.38135v1`](https://arxiv.org/abs/2612.38135v1)); compare Yilin Liu ([`hexagon:2612.00047v1`](https://hexagonmath.org/abs/2612.00047v1)) and Yi Yu ([`zenodo:24658308`](https://doi.org/10.5281/zenodo.24658308)). | `[PP][LEAN-COND]` [`arXiv:2612.02559v2`](https://arxiv.org/abs/2612.02559v2); true Zenodo [`10.5281/zenodo.25186663`](https://doi.org/10.5281/zenodo.25186663) (Concept `24603387`) |
| 2026-12-22 / 24 | Yi Yu; S. Hubbard | Unconditional explicit Chen: $\log N \ge 850{,}000$ with $P_2$ factors $\ge N^{1/10}$ (`zenodo:25513473` v5); under GRH: $N \ge \exp(\exp(13.375))$ (`hexagon:2610.00560v6`, conditional on explicit `(H3)`) | `[PP]` [`zenodo:25513473`](https://doi.org/10.5281/zenodo.25513473); [`hexagon:2610.00560v6`](https://hexagonmath.org/abs/2610.00560v6) |

*(Related explicit relaxations: Peter J. Campbell [`arXiv:2608.09488v1`](https://arxiv.org/abs/2608.09488v1) `[PP]` proves every $N \ge 2$ is $a+b$ with $\Omega(ab) \le 33$ unconditionally; Hoare–Lee–Pearce-Crump [`arXiv:2612.24886v1`](https://arxiv.org/abs/2612.24886v1) `[PP]` proves every even $n \ge 108$ is $p + \text{squarefree}$ coprime to any $k$ with $\omega(k) \le 5$.)*

---

### 4.2 The $(1+\alpha)$ Sieve Bridge Progression

Define **Proposition $(1+\alpha)$** ($1 \le \alpha \le 2$) to state that every sufficiently large even integer $N$ admits a representation $N = p + rq$ with $p, q \in \mathbb{P}$, $r \in \{1\} \cup \mathbb{P}$, and $r \le q^{\alpha - 1}$ (so $\alpha = 2$ is Chen's $1+2$ and $\alpha = 1$ is binary Goldbach $1+1$).

| Date | Authors | Exponent $\alpha$ | Regime & Hypotheses | Tier & Reference |
|---|---|---:|---|---|
| 1973 | J.-R. Chen | $2.0$ | Unconditional (asymptotic) | `[PR]` *Sci. Sinica* **16** (1973) |
| **2026-06 / 08** | **Jiamin Li, Jianya Liu** | **$1.9$** (and **$1.4$** cond.) | **Unconditional $(1+1.9)$** (remark: $1.894$) & twin-prime $(1-1.75)$; under weighted EH $\mathrm{WEH}(0.999)$, **$(1+1.4)$** and $(1-1.4)$ | `[PP]` [`arXiv:2606.05224v2`](https://arxiv.org/abs/2606.05224v2) |
| **2026-12-03** | **Jianzhao Wang, Taoyu Zhu, Xidan Song** | **$1.745928$** | **Unconditional** ($b = 93241/125000$, quadratic Chen weight, Lean 4 verified relative to analytic inputs; also pushes $D_{1,2} > 1.98819 H_N$) | `[PP][LEAN-COND]` [`arXiv:2612.04863v1`](https://arxiv.org/abs/2612.04863v1) |
| **2026-12-02** | **Zihao Guo, Nero Ziyu Li, Zhengwang Luo, Zihao Shen, Ziang Yan** | **$1.699998$** *(explicit)* & **$1.9996$** *(global)* | **Unconditional explicit threshold $N \ge E_7(14000)$** for $(1+1.699998)$ (current **arXiv record**; supersedes intermediate $1.73808$/$1.73307$/$1.70845$); PLUS **global $(1+1.9996)$ for ALL even $N \ge 4$** (inheriting Global $1+2$ hypotheses) | `[PP]` [`arXiv:2612.04463v1`](https://arxiv.org/abs/2612.04463v1); Zenodo [`10.5281/zenodo.24739367`](https://doi.org/10.5281/zenodo.24739367) |
| **2026-12-18** | **Kate Wenqi Zhu** | **$1.69977$** | **Unconditional** (with stacked $(1+1.69428)$ and twin-prime $(1-1.67174)$; compare Changxia Lin [`hexagon:2612.00670v1`](https://hexagonmath.org/abs/2612.00670v1), $b = 0.69979759$ conditional) | `[PP]` [`zenodo:25366118`](https://doi.org/10.5281/zenodo.25366118) |
| **2026-12-22** | **Baiying Liu** | **$1.664$** | **Unconditional pointwise** in every logarithmic interval $p/N \in I$ of length $\ge (\log N)^{-A}$ ($q > N^{0.055}$, $r = 1$ or prime $\le q^{0.664}$) | `[PP]` [`hexagon:2612.05999v1`](https://hexagonmath.org/abs/2612.05999v1) |
| **2026-12-23** | **Idriss Olivier Bado** | **$1.18$** *(conditional)* | **Conditional on distribution level $0.845$** (squarefree moduli, moving class $N \bmod d$); unconditionally valid for almost all even $N$ in blocks of length $\ge X^{0.69+\varepsilon}$ | `[PP]` [`hexagon:2612.06464v1`](https://hexagonmath.org/abs/2612.06464v1) |

*Structural note:* Positive weighted sieves remain bounded strictly away from $\alpha = 1$ even under full Elliott–Halberstam; without genuine parity-breaking Type II input, $\alpha \to 1$ cannot be reached.

---

### 4.3 Linnik–Goldbach Powers-of-2 Progression ($N = p_1 + p_2 + 2^{\nu_1} + \dots + 2^{\nu_K}$)

| Date | Authors | Unconditional $K$ | Conditional (Dirichlet GRH) $K$ | Tier & Primary Reference |
|---|---|---:|---:|---|
| 1951 / 1953 | Yu. V. Linnik | $\exists K < \infty$ (1953) | $\exists K < \infty$ (1951) | `[PR]` *Izv. Akad. Nauk SSSR* **15** (1951); *Mat. Sb.* **32** (1953) |
| 1975 | P. X. Gallagher | Simplified proof ($\exists K$) | — | `[PR]` *Mathematika* **22** (1975), 116–123 |
| 1998–99 | J. Liu, M.-C. Liu, T.-Z. Wang | $54{,}000$ | $200$ | `[PR]` *J. Théor. Nombres Bordeaux* **10** (1998); *Acta Arith.* **88** (1999) |
| 1999 | T.-Z. Wang | $2{,}250$ | $160$ | `[PR]` *Acta Math. Sinica* **42** (1999) |
| 2000–01 | H. Li (Hongze Li) | $1{,}906$ | — | `[PR]` *Acta Arith.* **98** (2001) |
| 2002 | D. R. Heath-Brown, J.-C. Puchta | $13$ | $7$ | `[PR]` *Asian J. Math.* **6** (2002), 535–566 |
| 2003 / 2009 | C. Elsholtz | $12$ | — | `[PP]`/`[PR]` Sieve/circle-method refinements |
| **2003 / 2020** | **J. Pintz, I. Z. Ruzsa** | **$8$** | $7$ (2003) | `[PR]` *Acta Arith.* **109** (2003); *Acta Math. Hungar.* **161** (2020), 569–582. **Best peer-reviewed unconditional record.** |
| 2026-05 / 07 | D. R. Johnston, T. Trudgian | — | $6$ | `[PP]` [`arXiv:2605.17825v2`](https://arxiv.org/abs/2605.17825v2) |
| **2026-10-11** | **Huixi Li, Zhixin Liu** | **$6$** | $5$ | `[PP]` [`arXiv:2610.15784v1`](https://arxiv.org/abs/2610.15784v1). **Best unconditional preprint record ($K=6$)** via signed representation functions & joint moments. |
| 2026-11 / 12 | A. D. Droll; W. Aquila | — | $4$ (**explicit** $N \ge 2e^{4\times 10^7}$, Aquila) | `[PP][LEAN-COND]` Droll; `[PP]` Aquila [`hexagon:2612.00021v1`](https://hexagonmath.org/abs/2612.00021v1) (`2026-12-01`) |
| **2026-12-23** | **Aolin Han** | — *(or **$3$** folding in Alpöge Nov 2026 Lean GRH, pending peer review)* | **$3$** (distinct odd primes $> N/(\log N)^{10}$ & 3 distinct powers $2^\nu \le N/(\log N)^{20}$) | `[PP][LEAN-COND]` [`hexagon:2612.06076v2`](https://hexagonmath.org/abs/2612.06076v2) (`v1` Dec 22, `v2` Dec 23). Proves $10^{-6}NL^3/(\log N)^2 < r_3^*(N) \le CN\log N$ under Dirichlet GRH; main theorem & numerical certificates **formalized in Lean 4** (`AolinHAN/Linnik-Goldbach-K3`). |

*(Explicit all-range and short-interval companions: Luo–Song et al. [`arXiv:2611.38910v1`](https://arxiv.org/abs/2611.38910v1) `[PP]` reduce all-even $N \ge 4$ with $K = 18$ powers of $2$ to a single high-range second-moment bound; Hao Yu [`arXiv:2612.07562v1`](https://arxiv.org/abs/2612.07562v1) `[PP]` proves almost-equal-prime Linnik–Goldbach $|p_i - N| \le N^\theta$ down to $\theta > 1/2$ under Dirichlet GRH.)*

---

### 4.4 Small-Cofactor & Polylogarithmic-Cofactor Goldbach ($2n = p + a q$)

Late 2026 introduced an operator-amplification route that bypasses the Selberg parity barrier for *small-cofactor* representations $2n = p + a q$ ($p, q$ prime, $a = p_1 \cdots p_K$ tiny), while simultaneously exposing a sharp structural wall at $K \le 2$:

1. **Fixed-shift parity break — Lü–Wang–Wu ([`arXiv:2610.20242v2`](https://arxiv.org/abs/2610.20242v2), rev. `2026-11-19`, `[PP]`):** Proves unconditionally $\sum_{p \le x} \mu(p+2) = o(\pi(x))$ via a $K$-prime-band determinant-moment amplifier (`SL_2` bilinear dispersion + Ramaré cofactor removal).
2. **Sub-exponential cofactor Goldbach — Richard Xu ([`zenodo:25208409`](https://doi.org/10.5281/zenodo.25208409), `2026-12-14`, `[PP][LEAN-COND]`):** Adapts the LWW engine to moving Goldbach shifts under Dirichlet GRH, proving $2n = p + a q$ with $a = p_1 \cdots p_K \le \exp(2K(\log 2n)^{1/5}) = (2n)^{o(1)}$ and asymptotic $(\mathfrak{S}(2n)(\log 2)^K + o(1))(2n)/\log^2(2n)$. Accompanied by Lean 4.36.0 repository (`480` reachable modules, `118,857` lines, `0` `sorry`/custom axioms; independent human prose-to-Lean statement audit pending). *(Compare also Karalis–Cleveland [`zenodo:24915629`](https://doi.org/10.5281/zenodo.24915629) `v4`, `2026-12-07` `[PP]`, claiming $a$ a product of $7$ primes $\le (\log N)^C$ under $\mathrm{QRH}(\beta_0)$.)*
3. **Polylogarithmic cofactor upgrade & $K \le 2$ hard no-go — [`release_nap_odd_q_downward`](../../release_nap_odd_q_downward/README.md) Waves S21–S25 & C1 (`2026-12-21`, `[PP][PY-CERT]` + Lean 4.36.0 cores):**
   - **Hard No-Go for $1+1$ (`Wave S21-3`):** Rigorously proves that the LWW/Xu operator-moment system is structurally **blocked at $K = 0$ ($a = 1$, binary Goldbach), $K = 1$, and $K = 2$** at every prime scale (pure diagonal Cauchy–Schwarz collapse when $|A| = 1$, vanishing Ramaré removal on primes, and infeasibility of the moment system for $K \le 2$).
   - **Polylog Upgrade (`Wave S24-3`):** Hostile audit of $52$ pinned Lean 4.36.0 files of `zenodo:25208409` upgrades Xu's sub-exponential cofactor to a **polylogarithmic cofactor** $a \le (\log N)^{C_{\mathrm{tot}}}$ at **$K = 20$** with audit-corrected $C_{\mathrm{tot}} = 7{,}365{,}322{,}096{,}325$ (at `arcQ = 2.001`) or $10{,}387{,}844{,}769{,}002$ (at `arcQ = 3`) over $\mathbb{Z}$ under Dirichlet GRH, and **100% unconditionally over $\mathbb{F}_q[T]$ via Weil RH (1948)** ($|a|_\infty \le n^{C_{\mathrm{tot}}}$ for all fixed $q \ge 3$, plus $q = 2$ with $T(T+1)$ parity).
   - **Tightening to $K = 14$ (`Waves C1 & S25`):** Establishes the Pigeonhole Floor Theorem ($\gamma \ge 2 + \varepsilon$), reduces **$K = 20 \to 14$** ($K = 13$ refuted), and combines with Max-Load Bohr-cluster `Good2_μ` (end-to-end Lean compilation of the polylog blueprint pending; standalone companion Lean 4.36.0 libraries verify `528/528` standard-axiom declarations across `ChenPosV2` [213], `Part2Core` [158], and `NapNewTheorems` [157]):
     - **Tier 1 ($\mu = 1, K = 14$):** $C_{\mathrm{tot}} = 3{,}143{,}391{,}625$.
     - **Tier 2 ($\mu = 2, K = 14$, zero-gap Lemma B):** $C_{\mathrm{tot}} = 290{,}547{,}392$ ($25{,}350\times$ reduction vs. S24-3).
     - **Tier 3 ($\mu \to \infty, K = 14$, blueprint):** $C_{\mathrm{tot}} = 15{,}941{,}831$ ($462{,}012\times$ reduction, within $1.74\%$ of the theoretical floor).

---

## 5. Parity Barrier, Bounded Prime Gaps, AP Distribution Levels & Chowla/Elliott Landscape

### 5.1 Sieve Parity Barrier & Prime-Producing Sieve Obstructions

- **Selberg Parity Problem (1949 `[PR]`):** Linear and combinatorial sieves fed solely by Type I / level-of-distribution input (even full Elliott–Halberstam) cannot separate $\mu(n) = +1$ from $\mu(n) = -1$, capping lower bounds at $P_2$ (Friedlander–Iwaniec, *Opera de Cribro*, AMS 2010 `[PR]`).
- **Ford–Maynard ([`arXiv:2407.14368v1`](https://arxiv.org/abs/2407.14368v1), July 2024 `[PP]`):** Develops the general non-iterative geometric sieve integrating Type I range $\gamma$ and Type II range $[\theta, \theta+\nu]$ simultaneously; proves (Theorem 2.1) that for every $\gamma < 1$ there exists $\nu_0(\gamma) > 0$ such that narrow Type II ranges $\nu \le \nu_0(\gamma)$ admit bounded non-negative sequences $(a_n)$ matching all Type I/II inputs yet satisfying **$a_p = 0$ for all primes $p$**.
- **Late-2026 Integer Parity-Obstruction Cluster (`2026-12` `[PP]`):** Multiple independent Dec 2026 studies confirm that pointwise integer $1+1$ remains blocked:
  - **Muhamad Wakid** ([`hexagon:2612.04274v2`](https://hexagonmath.org/abs/2612.04274v2) / [`zenodo:25596036`](https://doi.org/10.5281/zenodo.25596036), `2026-12-24`; [`hexagon:2612.06797v1`](https://hexagonmath.org/abs/2612.06797v1), `2026-12-23`): sharp Ford–Tenenbaum error profile for central Möbius divisor sums near $\sqrt{N}$ leaving the signed cofactor remainder $T_K$ open, plus sharp four-factor extremal continuous-sieve measures.
  - **Yuqi Feng** ([`zenodo:25568515`](https://doi.org/10.5281/zenodo.25568515), `2026-12-23`): minimum polynomial minorant degree from cofactor moments on typical sum/difference lines is $\asymp \sqrt{\log T / \log\log T}$; lower degrees allow exact deletion or doubling of prime pairs.
  - **Brice Pouly** ([`hexagon:2612.06471v1`](https://hexagonmath.org/abs/2612.06471v1) / [`zenodo:25557321`](https://doi.org/10.5281/zenodo.25557321), `2026-12-23`), **Joshua Kovacich** ([`hexagon:2612.05749v1`](https://hexagonmath.org/abs/2612.05749v1), `2026-12-22`, proving subpower Möbius tests never force primes, answering Reichardt [`hexagon:2612.01296v1`](https://hexagonmath.org/abs/2612.01296v1)), **Huixi Li** ([`hexagon:2612.06030v1`](https://hexagonmath.org/abs/2612.06030v1), `2026-12-22`, proving $\beta(2) < 4 - 1/300$ and analyzing Möbius divisibility up to $<1/2$), and **Shuyue Wei** ([`arXiv:2612.32446v1`](https://arxiv.org/abs/2612.32446v1) / [`zenodo:25423772`](https://doi.org/10.5281/zenodo.25423772), `2026-12-19`, `[PP][LEAN-COND]` discharging short-divisor main term H1 while noting error H2 and parity remain open).

---

### 5.2 Bounded Prime Gaps Progression ($H_1 := \liminf_{n\to\infty}(p_{n+1} - p_n)$)

| Date | Authors | Unconditional $H_1$ | Conditional (GEH) | Tier & Primary Reference |
|---|---|---:|---:|---|
| 2014 | Y. Zhang | $\le 7 \times 10^7$ | — | `[PR]` *Annals of Math.* **179** (2014), 1121–1174 |
| 2015 | J. Maynard | $\le 600$ | $\le 12$ | `[PR]` *Annals of Math.* **181** (2015), 383–413 |
| **2014** | **Polymath8b** | **$\le 246$** | **$\le 6$** | `[PR]` *Res. Math. Sci.* **1** (2014). **Best peer-reviewed record.** |
| 2026-08-31 | J. Stadlmann | $\le 240$ | — | `[PP]` [`arXiv:2608.31126v1`](https://arxiv.org/abs/2608.31126v1) |
| 2026-09–11 | Song–Yue $\to$ Axiom $\to$ OpenAI $\to$ Sharifi | $236 \to 212 \to 186 \to 182$ | — | `[PP]` Pre-Dec 2026 optimization cascade |
| **2026-12-02** | **Zhao Song, Song Yue** | **$\le 176$** | — | `[PP]` [`arXiv:2612.03693v1`](https://arxiv.org/abs/2612.03693v1) (324 pp., **best arXiv record**) |
| **2026-12-19** | **Zhao Song, Song Yue** | **$\le 156$** *(via `01611` 168, `02215` 162)* | — | `[PP]` [`hexagon:2612.03065v1`](https://hexagonmath.org/abs/2612.03065v1) (**best Hexagon record**; compare Xinrui Li [`hexagon:2612.01881v3`](https://hexagonmath.org/abs/2612.01881v3) $168$ with Lean & [`hexagon:2612.03948`](https://hexagonmath.org/abs/2612.03948) GEH gaps $\le 4$ or $6,6$) |

*(Related density benchmark: Huixi Li & Chaohang Ma [`arXiv:2612.31565v1`](https://arxiv.org/abs/2612.31565v1), `2026-12-18` `[PP]`, prove that prime gaps occurring infinitely often have lower Banach density $\ge 1/6$.)*

---

### 5.3 Primes & Semiprimes in Arithmetic Progressions (Level of Distribution $\theta$)

| Date | Authors | Level $\theta$ ($q \le x^{\theta - \varepsilon}$) | Weight / Moduli Class & Applications | Tier & Primary Reference |
|---|---|---:|---|---|
| **1965** | E. Bombieri; A. I. Vinogradov | **$1/2$** | Arbitrary residue classes, absolute value average (**Bombieri–Vinogradov**) | `[PR]` *Mathematika* **12** (1965); *Izv. Akad. Nauk* **29** (1965) |
| 1968–70 | P. D. T. A. Elliott, H. Halberstam | $1$ *(Conjectured)* | **Elliott–Halberstam Conjecture (EH)** — still open | `[PR]` *Symposia Math.* **IV** (1970), 59–72 |
| 1986–89 | E. Bombieri, J. Friedlander, H. Iwaniec | **$4/7$** ($\approx 0.5714$) | Well-factorable weights ($4/7$); fixed $a$, arbitrary weights $> 1/2$ ($1/2 + \delta$) | `[PR]` *Acta Math.* **156** (1986); *Math. Ann.* **277** (1987); *J. AMS* **2** (1989) |
| **2020 / 2025** | **J. Maynard** | **$3/5$** ($0.60$) / **$7/12$** | Triply well-factorable weights ($3/5$); linear sieve weights ($7/12$) | `[PR]` *Memoirs AMS* (2025; [`arXiv:2006.06572`](https://arxiv.org/abs/2006.06572)) |
| 2023-08 | J. D. Lichtman (app. S. Drappeau) | **$66/107$** ($\approx 0.6168$) | Triply well-factorable unconditionally ($5/8$ under Selberg eigenvalue conj.); twin prime upper bound $3.2290$, **Goldbach upper bound $G(a) \le (3.3907+o(1))\Pi_a(a)$** | `[PP]` [`arXiv:2309.08522v1`](https://arxiv.org/abs/2309.08522v1) |
| **2025-05 / 06** | **Alexandru Pascadi** | **$5/8 - \varepsilon$** ($0.625$) | **Unconditional record for primes & smooth numbers** (triply well-factorable weights; $3/5 - \varepsilon$ for upper-bound linear sieve weights), **completely removing Selberg's eigenvalue conjecture** via exceptional Maass-form large sieves; twin prime upper bound $3.203$ | `[PP]` [`arXiv:2505.00653v2`](https://arxiv.org/abs/2505.00653v2) |
| 2026-11 / 12 | Runbo Li | **$10/19$** ($\approx 0.5263$) to **$5/8$** | Unconditional multilinear-weighted prime equidistribution: $10/19$ arbitrary weights (improving Maynard's $11/21$), $8/15$ unbalanced bilinear, $13/24$ balanced bilinear, $73/127$ trilinear, approaching $5/8$ | `[PP]` [`arXiv:2611.29075v2`](https://arxiv.org/abs/2611.29075v2) |
| **2026-12-20** | **Firuz Rakhmonov** | **$6/11 - \varepsilon$** ($\approx 0.5455$, at $\alpha = 5/11$) | **Unconditional, uniform-in-$N$ level $\vartheta(\alpha) = \frac{1}{2} + \min(\frac{2\alpha-1/2}{9}, \frac{1}{2}-\alpha) - \varepsilon > 1/2$** for balanced semiprimes $p_1 p_2 \equiv N \pmod{qr}$ ($p_1 \asymp N^\alpha$, well-factorable squarefree $qr$), via Linnik dispersion **without $\mathrm{GL}_2$ spectral theory**; improves balanced Chen switching upper constant from $4\ln 3 \approx 4.3944$ to **$\frac{1}{3} + \ln(\frac{25\sqrt{15}}{2}) \approx 4.2123$** | `[PP]` [`arXiv:2612.33502v1`](https://arxiv.org/abs/2612.33502v1) |

**Companion 2024–2026 analytic engines powering integer sieve/circle-method bounds:**
- **Zero density:** Guth–Maynard ([`arXiv:2405.20552v2`](https://arxiv.org/abs/2405.20552v2), `[PP]`) broke the 1940 Ingham / 1972 Huxley $12/5$ barrier to $N(\sigma, T) \le T^{30(1-\sigma)/13 + o(1)}$ (PNT in all intervals $y \ge x^{17/30+\varepsilon}$); Chen–Gupta–Li ([`arXiv:2507.08296v2`](https://arxiv.org/abs/2507.08296v2), `[PP]`) extended this to Dirichlet $L$-functions at $7/3$ (least Goldbach number in APs $G(p, k) \ll_\varepsilon p^{7/6+\varepsilon}$).
- **Prime exponential sums:** Maynard–Pandey–Radziwiłł ([`arXiv:2608.14777v1`](https://arxiv.org/abs/2608.14777v1), `[PP]`) broke Vinogradov's 89-year-old minor-arc exponent $4/5$ to **$19/24$**.
- **Bilinear Kloosterman & sign changes:** Pascadi ([`arXiv:2511.08445v2`](https://arxiv.org/abs/2511.08445v2), [`arXiv:2611.34917v1`](https://arxiv.org/abs/2611.34917v1), `[PP]`) and Blomer–Pascadi ([`arXiv:2607.24311v1`](https://arxiv.org/abs/2607.24311v1), `[PP]`) broke the composite-modulus Pólya–Vinogradov range and saved $N^{1/12}A^{1/3}$ in Kloosterman fractions; on `2026-12-15`, Matomäki–Xi ([`arXiv:2612.24239v1`](https://arxiv.org/abs/2612.24239v1)) and Hu–Liu–Zhang ([`arXiv:2612.24251v1`](https://arxiv.org/abs/2612.24251v1)) independently proved unconditional sign changes of $\mathrm{Kl}(1, n)$ on squarefree $P_3$ moduli ($\Omega(n) \le 3$).

> **Retraction & Integrity Guard (Do NOT Cite as Active Benchmarks):**
> - [`arXiv:2611.09007v2`](https://arxiv.org/abs/2611.09007v2) (Qazaqzeh–Rawashdeh, claimed binary Goldbach proof): **withdrawn `2026-11-21`** (*"A couple of flaws have been identified"*).
> - [`hexagon:2612.05578v1`](https://hexagonmath.org/abs/2612.05578v1) (Runbo Li, claimed fixed-residue BV to $0.50025$): **withdrawn `2026-12-21`** (*"Pouly's result cannot be applied here"*).
> - [`zenodo:24190360`](https://doi.org/10.5281/zenodo.24190360) (Frohman, claimed parity-barrier break): **withdrawn**, superseded by no-go theorem [`zenodo:24810466`](https://doi.org/10.5281/zenodo.24810466).
> - [`zenodo:22020981`](https://doi.org/10.5281/zenodo.22020981) (Ross, Goldbach for primorials): **withdrawn** (invalid Vaughan calibration); [`zenodo:20255521`](https://doi.org/10.5281/zenodo.20255521): **HTTP 410 deleted**.

---

### 5.4 Chowla, Elliott & Shifted-Prime Möbius Benchmarks ($\mathbb{Z}$ and $\mathbb{F}_q[T]$)

| Date | Authors | Setting | Milestone Result & Exact Scope | Tier & Primary Reference |
|---|---|---|---|---|
| 2016 | K. Matomäki, M. Radziwiłł | $\mathbb{Z}$ | Multiplicative functions average in almost all short intervals $[x, x+h]$ for any $h \to \infty$ | `[PR]` *Annals of Math.* **183** (2016), 1015–1056 |
| 2016 | T. Tao | $\mathbb{Z}$ | **Logarithmic 2-point Chowla:** $\frac{1}{\log x}\sum_{n \le x}\frac{\lambda(n)\lambda(n+h)}{n} = o(1)$ | `[PR]` *Forum Math. Pi* **4** (2016), e7 |
| 2019 / 2023 | T. Tao, J. Teräväinen (and MRTTZ 2023) | $\mathbb{Z}$ | All odd-order logarithmic Chowla correlations (2019); higher Gowers uniformity of bounded multiplicative functions on average in short intervals (2023) | `[PR]` *J. Eur. Math. Soc.* **21** (2019); *Annals of Math.* **197** (2023) |
| 2021 / 2023 | H. A. Helfgott, M. Radziwiłł; C. Pilatte | $\mathbb{Z}$ | Local expansion of prime divisibility graph $\to$ quantitative log 2-point Chowla $\ll (\log x)^{1-c}$ (Pilatte; applied by Tao–Teräväinen [`arXiv:2512.01739v2`](https://arxiv.org/abs/2512.01739v2)) | `[PP]` [`arXiv:2103.06853`](https://arxiv.org/abs/2103.06853); [`arXiv:2310.19357v3`](https://arxiv.org/abs/2310.19357v3) |
| 2022–2024 | W. Sawin, M. Shusterman; O. Klurman, A. P. Mangerel, J. Teräväinen; W. Sawin | $\mathbb{F}_q[T]$ | Fixed-$q$ $k$-point Chowla for odd $q > p^2 k^2 e^2$ (SS 2022); all-$q$ logarithmic 2-pt Chowla/Elliott (KMT 2023); squarefree-AP factorization square-root cancellation (Sawin 2024) | `[PR]` *Annals* **196** (2022); *Mathematika* **69** (2023); *Acta Math.* **233** (2024) |
| **2026-08 / 12** | **Jizhou Guo** | $\mathbb{Z}$ | **Two-point logarithmic Chowla at growing shifts:** $\int_1^x |\mathsf{A}_h(U)|\frac{dU}{U} \ll_\eta L^{1-c_\eta}$ uniformly for $h \le \exp(L^\eta)$ (and tails to $h \le x$) outside an exceptional conductor trace $\mathcal{E}$ (removed by Dedekind ERH / Dirichlet GRH) | `[PP]` [`arXiv:2608.23500v5`](https://arxiv.org/abs/2608.23500v5) (109 pp., v5 `2026-12-21`) |
| 2026-10 | K. Matomäki, M. Pandey, J. Pliego, J. Teräväinen, M. Wang | $\mathbb{Z}$ | All-interval higher-order Gowers $U^s$ uniformity of primes down to $H \ge X^{3/5+\varepsilon}$ (breaking $5/8$) and Möbius cancellation in all intervals $H \ge X^{19/35+\varepsilon}$ (breaking $11/20$) | `[PP]` [`arXiv:2610.09567v1`](https://arxiv.org/abs/2610.09567v1) |
| **2026-10 / 11** | **Guangshi Lü, Zhiwei Wang, Jie Wu** | $\mathbb{Z}$ | **Unconditional fixed-shift parity break:** $\sum_{p \le x} \mu(p+2) = o(\pi(x))$ (Hardy–Littlewood–Chowla model case) via $K$-band determinant-moment amplification | `[PP]` [`arXiv:2610.20242v2`](https://arxiv.org/abs/2610.20242v2) (rev. `2026-11-19`) |
| **2026-11-20** | **Jared Duker Lichtman** | $\mathbb{Z}$ | **Quantitative unweighted binary Chowla & HLC (fixed shifts):** $\sum_{n \le X}\mu(n)\mu(n+1) \ll_\varepsilon X(\log X)^{-1+\varepsilon}$ and $\sum_{p \le X}\mu(p+2) \ll_\varepsilon \pi(X)(\log X)^{-1/2+\varepsilon}$ | `[PP]` [`arXiv:2611.28392v1`](https://arxiv.org/abs/2611.28392v1) |
| **2026-12-09** | **Scott D. Hughes** | $\mathbb{Z}$ | **Fixed positive-slope affine pairs & shifted-prime Cramér comparison:** $\sum_{n \le x}\mu(a_1n+b_1)f(a_2n+b_2) \ll x L^{-1/2+\eta}$ (and $L^{-1+\eta}$ for two Möbius/Liouville) uniformly for 1-bounded multiplicative $f$; $\sum_{p\le x}(\log p)f(ap+\nu) = \sum_{n\le x}\Lambda_w(n)f(an+\nu) + O(xL^{-1/2+\eta})$ for $L^{B_0} \le w \le \exp(L^{1/2})$ (does **not** reach reflections $N-p$ or power roughness $w = x^\eta$) | `[PP][LEAN-COND]` [`arXiv:2612.15815v1`](https://arxiv.org/abs/2612.15815v1) |
| **2026-12-20** | **Ziwei Hong** | $\mathbb{Z}$ | **Ternary Möbius with one small variable:** $S_\mu(H,N) = \sum_{n_1+n_2+n_3=N,\,n_3\le H}\mu(n_1n_2n_3) = o(NH)$ unconditionally whenever **$H/\log\log\log N \to \infty$** (stalling just above binary reflection $H = 1$!); under Dirichlet GRH, **$S_\mu(N,N) \ll_\varepsilon N^{7/4+\varepsilon}$** (improving $15/8$) | `[PP]` [`arXiv:2612.32741v1`](https://arxiv.org/abs/2612.32741v1) |
| 2026-12 | Y. Li, Y. Liu, Z. Luo, X. Song; Our Goldbach; B. Pouly | $\mathbb{Z}$ | **Corrádi–Kátai** $\sum_{n<N}\lambda(n)\lambda(N-n) = o(N)$ formalized in Lean 4 under Dirichlet GRH (`hexagon:2612.01196v3`, `arXiv:2612.38135v1` Thm. 1); corrected all-order positive-slope Elliott under Dirichlet GRH (`hexagon:2612.02133v2` / `zenodo:25441937`, Lean 4.37.0) | `[PP][LEAN-COND]` [`hexagon:2612.01196v3`](https://hexagonmath.org/abs/2612.01196v3), [`arXiv:2612.38135v1`](https://arxiv.org/abs/2612.38135v1), [`hexagon:2612.02133v2`](https://hexagonmath.org/abs/2612.02133v2) |
| **2026-12** | **Wang–Du–Song; Du; Chen; Luo–Du–Wang; Du–Wang–Shen** | $\mathbb{F}_q[T]$ | **All fixed $q = 2^a \ge 2$:** uniform exponential $k$-point Chowla $q^{-\delta_k n}$ (`hexagon:2612.01386v1`, `[LEAN-UNCOND]`). **All fixed $q \ge 2$:** qualitative $o(1)$ uniform multipoint twisted Chowla (Sihan Chen [`hexagon:2612.02251v1`](https://hexagonmath.org/abs/2612.02251v1), `[PP]`). **All fixed $q = 3^k$:** uniform exponential 2-pt Chowla $O_q(q^{-c_q n})$ ([`hexagon:2612.02389v2`](https://hexagonmath.org/abs/2612.02389v2) 19/19 Lean tasks, [`hexagon:2612.02854v1`](https://hexagonmath.org/abs/2612.02854v1)). **All fixed odd $\mathbb{F}_q$:** uniform shifted-prime & Goldbach-reflection Möbius cancellation **$\ll_{q,\varepsilon} n^{-1/2+\varepsilon}$** ([`hexagon:2612.02853v1`](https://hexagonmath.org/abs/2612.02853v1), exact $\mathbb{F}_q[T]$ analogue of Lichtman `2611.28392v1` but uniform over **all** shifts and reflections!) | `[PP]` + `[LEAN-UNCOND]` (`01205`, `01386`, `02389`) / `[PY-CERT]` (`02853`, `02854`) |

*(Disambiguation: Jiahe Shen [`arXiv:2612.34089v1`](https://arxiv.org/abs/2612.34089v1), `2026-12-21` `[PP]`, unconditionally resolves Chowla's **$L(1/2,\chi) \ne 0$ nonvanishing conjecture** over every fixed global function field of odd characteristic with vanishing proportion $O_F(n^{-1/2000})$, removing all restrictions of Koymans–Pagano–Shusterman [`arXiv:2609.11855v1`](https://arxiv.org/abs/2609.11855v1); this is distinct from Möbius-autocorrelation Chowla.)*

---

## 6. Finite-Field $\mathbb{F}_q[T]$ Goldbach & Twin-Prime Benchmark Timeline (1965–`2026-12-24`)

Over $\mathbb{F}_q[T]$, Weil's Riemann Hypothesis for curves (1948 `[PR]`) and Hayes's mixed character theory (1965 `[PR]`) are unconditional, and polynomial differentiation / Frobenius maps supply algebraic structures absent over $\mathbb{Z}$. For the deep technical anatomy of the late-2026 breakthroughs, see [`02_finite_field_frontier_2026.md`](./02_finite_field_frontier_2026.md).

### 6.1 Classical, Ternary & Large-$q$ Foundations (1965–2025)

| Year | Authors | Regime | Theorem / Benchmark | Tier & Primary Reference |
|---:|---|---|---|---|
| 1965–66 | D. R. Hayes | Fixed $q$, large $n$ (Ternary) | Distribution of irreducibles in APs/short intervals (Hayes characters, 1965); polynomial Vinogradov 3-primes theorem for large degree (1966) | `[PR]` *Trans. AMS* **117** (1965), 101–127; *Acta Arith.* **11** (1966), 461–488 |
| **1991** | **G. W. Effinger, D. R. Hayes** | **All $q$, all $n \ge 2$ (Ternary)** | **Complete Solution to the Polynomial 3-Primes Problem:** Every odd monic $M \in \mathbb{F}_q[T]$ of degree $r \ge 2$ over every $\mathbb{F}_q$ is a sum of three monic irreducibles (one of degree $r$, two of lesser degree), with sole quadratic exception family $M = T^2 + a$ over even $q$ | `[PR]` *Bull. AMS* **24** (1991), 317–322; *Additive Number Theory of Polynomials Over a Finite Field* (OUP, 1991) |
| 2008 | P. Pollack | Large $q$ / fixed degree | Uniform function-field Bateman–Horn via explicit Chebotarev density theorem | `[PR]` *Proc. LMS* (3) **97** (2008), 545–567 |
| 2009 | A. O. Bender, P. Pollack | Large-$q$ limit ($q \to \infty$) | Quantitative binary Goldbach and twin-prime asymptotics for odd $q$ large relative to $n$ | `[PP]` [`arXiv:0912.1702v1`](https://arxiv.org/abs/0912.1702v1) |
| 2011 | P. Pollack | Fixed $q$ (Exceptional set) | Unconditional square-root exceptional set $\ll_q q^{n/2} n^C$ for binary Goldbach over $\mathbb{F}_q[T]$ | `[PR]` *Int. J. Number Theory* **7** (2011), 579–591 |
| 2014–15 | D. Carmon, Z. Rudnick; D. Carmon | Large-$q$ limit ($q \to \infty$) | $k$-point Möbius autocorrelation (Chowla) in odd char (2014) and char 2 (2015) | `[PR]` *Q. J. Math.* **65** (2014); *Phil. Trans. Roy. Soc. A* **373** (2015) |
| 2020 | O. Gorodetsky | Fixed $q$, large $n$ | Mean values of factorization functions in short intervals and APs up to square-root range ($\theta < 1/2$) | `[PR]` *Mathematika* **66** (2020), 373–394 |
| **2022** | **W. Sawin, M. Shusterman** | **Fixed $q$, large $n$** | **First fixed-$q$ resolution of Twin Primes & Binary Goldbach** over $\mathbb{F}_q[T]$: exact power-saving asymptotics for odd **$q > 685{,}090\,p^2$** (excludes all prime fields $q = p$ and char $2$) | `[PR]` *Annals of Math.* (2) **196** (2022), 457–506 ([`arXiv:1808.04001v2`](https://arxiv.org/abs/1808.04001v2)); quadratic Bateman–Horn *Invent. Math.* **229** (2022) |
| **2024** | **W. Sawin** | **Fixed $q$, large $n$** | Square-root cancellation for factorization functions ($\mu, \Lambda, d_k$) over squarefree progressions in $\mathbb{F}_q[t]$ with level $\to 1$ as $q \to \infty$ (works for **prime fields $q = p$**) | `[PR]` *Acta Math.* **233** (2024), 285–418 ([`arXiv:2102.09730v2`](https://arxiv.org/abs/2102.09730v2)) |
| 2025-12 | W. Sawin, M. Shusterman | Large fixed $q$ | Short sums of trace functions to squarefree moduli (function-field Hooley Hypothesis $R^*$) | `[PP]` [`arXiv:2512.24080v1`](https://arxiv.org/abs/2512.24080v1) |

---

### 6.2 The Late-2026 Full-Finite-Field Threshold-Compression Timeline (Fixed $q$, Large $n$)

Between November 13 and December 23, 2026, the fixed-$q$ threshold collapsed from $q > 10^{200}$ (first odd prime fields) all the way to **every fixed finite field $\mathbb{F}_q$ ($q = p^a \ge 2$)**:

| Date | Authors | Field Scope ($q = p^a$) | Precision / Headline Result | Primary Method | Tier & Identifier |
|---|---|---|---|---|---|
| 2026-10-05 | A. Chatterjee | Fixed $q \ne 2$ | Two-point Chowla for *truncated* $\mu_M$ ($M \le N/(C\log N)$) | Bivariate Erdős–Kac + Brun sieve | `[PP]` [`arXiv:2610.06471v1`](https://arxiv.org/abs/2610.06471v1) |
| 2026-11-13 | H. Gou, V. Y. Wang, M. W. Xu | Odd **$q > 10^{200}$** (incl. prime fields $q = p$) | Exact uniform $1 + O_q(q^{-n/24})$ Goldbach & prime pairs (first fixed odd prime fields) | Sawin (2024) + Das–Howe + discriminant cohomology | `[PP]` [`arXiv:2611.18825v1`](https://arxiv.org/abs/2611.18825v1) |
| 2026-12-03 | `nap` (`CappuChira`) | Odd **$q \ge 27.44\text{M}$** (Goldbach), **$7.94\text{M}$** (prime pairs), **$6.04\text{M}$** (small-rad twins) | Exact power-saving asymptotics (beats $23/24$ for $q > 1.924 \times 10^{14}$); published-inputs only | Bihomogeneous Segre $\mathcal{O}(1,1)$ Betti bounds + hyperplane excision | `[PP][PY-CERT][LEAN-COND]` [`zenodo:24787721`](https://doi.org/10.5281/zenodo.24787721) |
| 2026-12-05 | `l-tinuviel` | Char 2 **$q \ge 2^{13}$**; odd **$q > 243 p^2$** | Power-saving twin primes & Goldbach ($2819\times$ below Sawin–Shusterman); $(P_1, P_1, P_4)$ triples | Asymmetric divisor switching | `[PP][PY-CERT][LEAN-COND]` [`zenodo:24860219`](https://doi.org/10.5281/zenodo.24860219) |
| 2026-12-07/08 | Ruiyi Zhang (`ryzfsu`) | $\mathbb{F}_3[t]$ (and $q \ge 3$ mod $X^k$) | Elementary Stepanov–Bombieri proof of Hayes Weil-RH in Lean 4.35.0 (later generalized to all $\mathbb{F}_q$ in `OddTwin.HayesWeilRHAll`); explicit $|E_n| \le \min\{3^n, 3^{90}n^3\sqrt{3^n}\}$ | Explicit Artin–Schreier/Kummer towers (zero curve-RH axiom) | `[PP][LEAN-UNCOND]` [`zenodo:24936052`](https://doi.org/10.5281/zenodo.24936052) + `24945999`–`24946179` |
| 2026-12-10 | Zachery Conn | Char 2 **$q = 2^a \ge 2^{19}$** | First fixed-$q$ char-2 power-saving $k$-point Chowla & twin primes ($\varepsilon = 1/4\times 10^7$) | Berlekamp discriminant on 4th-power fibres + Artin–Schreier étale cohomology (Lean 4.35.0, 36 modules) | `[PP][LEAN-UNCOND]` [`hexagon:2612.01091v1`](https://hexagonmath.org/abs/2612.01091v1) |
| 2026-12-11 | H. Wang, C. Du, X. Song | **All char 2 ($q = 2^a \ge 2$)** | Fibrewise & ordinary $L$-point Chowla $O_{q,\mathbf{h}}((\log n)^2/n^2)$ down to $q = 2$ | Elementary char-2 trace formula + 3-step Frobenius differencing (135 Lean 4.36.0 modules) | `[PP][PY-CERT][LEAN-UNCOND]` [`hexagon:2612.01205v1`](https://hexagonmath.org/abs/2612.01205v1), [`zenodo:25063772`](https://doi.org/10.5281/zenodo.25063772) |
| 2026-12-11 | Meng Tong | Odd **$q \ge 50{,}000$** (incl. prime fields) | Uniform power saving $\eta = 1/7{,}000$ for Goldbach & prime pairs ($q \ge 10^{10}$ for $1/24$) | Bidegree-$(1,1)$ Betti bounds + GWX Prop. 7.2 + Sawin (2024) | `[PP]` [`hexagon:2612.01293v1`](https://hexagonmath.org/abs/2612.01293v1) |
| 2026-12-12 | J. D. Lichtman | Odd **$q > (600ep)^2$** | 6-page short proof of power-saving twin primes & Goldbach | Deligne + 2-adic étale cohomology + pole-comparison short-divisor trick | `[PP]` [`hexagon:2612.01398v1`](https://hexagonmath.org/abs/2612.01398v1) |
| 2026-12-12/13 | Changlong Du | **All char 2 ($q = 2^a \ge 2$)** | Uniform exponential $k$-point Chowla $q^{-\delta_k n}$ (`01386v1`); shifted-prime $\mu,\lambda$ cancellation without curve RH (`01583v1`) | Char-2 Frobenius-kernel fibres & bilinear sums up to $1/3$ range | `[PP][LEAN-UNCOND]` [`hexagon:2612.01386v1`](https://hexagonmath.org/abs/2612.01386v1), [`hexagon:2612.01583v1`](https://hexagonmath.org/abs/2612.01583v1) |
| 2026-12-13 | Sihan Chen | **Every fixed $\mathbb{F}_q$ ($q \ge 2$)** | Adjacent-degree $(n, n-1)$ Goldbach existence for **all fixed $q \ge 2$**: exact $1+o(1)$ in char 2, uniform $\liminf \ge 1/6$ in odd char (also all-$q$ qualitative multipoint twisted Chowla in `2612.02251v1`) | Critical polynomials (rational-derivative-preserving translations) | `[PP]` [`hexagon:2612.01695v1`](https://hexagonmath.org/abs/2612.01695v1) / [`zenodo:25156224`](https://doi.org/10.5281/zenodo.25156224); [`hexagon:2612.02251v1`](https://hexagonmath.org/abs/2612.02251v1) |
| **2026-12-14** | **Changlong Du** | **All char 2 ($q = 2^a \ge 2$)** | **Exact $1 + o_q(1)$ uniform Hardy–Littlewood asymptotics** for both twin primes and strong $(n, n-1)$ binary Goldbach down to $q = 2$ | Gevrey-$G^2$ half-edge collar + Frobenius-kernel fibres + mod-$8\mathcal{W}$ Witt decomposition (457 Lean 4.36.0 files) | `[PP][PY-CERT][LEAN-UNCOND]` [`hexagon:2612.02006v1`](https://hexagonmath.org/abs/2612.02006v1), [`zenodo:25184003`](https://doi.org/10.5281/zenodo.25184003) (Concept `25012626`) |
| 2026-12-15 | Huixi Li, Junfeng Li | All chars, $q \ge q_0(g)$ | Uniform Bateman–Horn & mixed Möbius–prime correlations for arbitrary separable systems $P_1, \dots, P_t \in \mathbb{F}_q[T][Z]$ ($\eta = 1/(1000\max(3,g)^4)$) | Exterior-power sheaf traces + inertia-transposition substitution | `[PP]` [`hexagon:2612.02487v1`](https://hexagonmath.org/abs/2612.02487v1) |
| 2026-12-15/16 | Z. Luo, C. Du, H. Wang; C. Du, H. Wang, Z. Shen | **All char 3 ($q = 3^k$)** & **all odd $q$** | Two independent char-3 2-pt Chowla proofs (`02389v2`, 19/19 Lean tasks); pure-1D exponential Chowla $O_q(q^{-c_q n})$ & Cartier slices Type I to $2/3$ (`02854v1`); uniform all-odd-$q$ shifted-prime Möbius $O_{q,\varepsilon}(n^{-1/2+\varepsilon})$ (`02853v1`) | Cube-branch packing + 1D mixed Bombieri–Weil + Weil–Rhin Hayes RH + Deligne Weil II | `[PP][PY-CERT]` + `[LEAN-UNCOND]` (`02389v2`): [`hexagon:2612.02389v2`](https://hexagonmath.org/abs/2612.02389v2), [`hexagon:2612.02853v1`](https://hexagonmath.org/abs/2612.02853v1), [`hexagon:2612.02854v1`](https://hexagonmath.org/abs/2612.02854v1) |
| 2026-12-15/16 | `OurGoldbachProofs/anon-manuscript` (#17 & #18) | Odd $q \ge 1{,}511$; char 2 $q \ge 2^{12}$; all $q \ge 2$ | Power-saving twin primes & Goldbach for odd $q \ge 1{,}511$ & char 2 $q \ge 2^{12}$ (#17); breaks Pollack's $q^{n/2}$ exceptional-set wall to $|E_n| \ll q^{0.12347998 n}$ for every fixed $q \ge 2$ (#18 Thm. IV) | Tagged-root Row I / Gysin reduction (#17); $\mathrm{GL}_2(\theta=0)$ + additive-energy simplex certs (#18) | `[PP][PY-CERT]` Anonymous working manuscripts (#17, #18) |
| 2026-12-17/19 | Zihao Shen (`QSSXHH` working draft) | All odd $p \ge 5$ (and exact **$q \ge 709$**, $q = 625$) | **Zero-Paper-17 sharpening:** $E(q) \le 0.002154$, $E(5^f) \le 0.00001190$, $E(7^f) \le 0.00007229$. **With Paper 17 (`CERT AG46-DIAG709`):** exact $E(q) = 0$ for all odd $q \ge 709$ & $q = 625$ (133 open fields; sharp single-fiber No-Go cliff at $q = 701$) | Free affine bilinear kernel + positive-weight short sieves; Paper 17 Row I + coupled CSM + Hermite mixed volumes (unrefereed, **not Lean-formalized**) | `[PP][PY-CERT]` Working draft (`QSSXHH/fq-char3-exp-two-point-chowla-uniform`, see [`release_qssxhh`](../../release_qssxhh/README.md)) |
| **2026-12-23** | **C. Du, Z. Shen, H. Wang (`v0.6.0`)** | **EVERY fixed finite field $\mathbb{F}_q$ ($q = p^a \ge 2$)** | **Unconditional uniform existence of BOTH twin primes & binary Goldbach for every fixed $q \ge 2$**, exact $1 + o_q(1)$ for all $q = 2^a$, all $q = 3^a$, all odd $q \ge 1087$, and $q = 625$; $E(q) \le 0.00389$ ($>99.611\%$) on remaining **189** odd prime powers ($E(5^a) \le 0.000206$, $E(7^a) \le 0.000543$); Möbius–hyperbola cancellation over **$52.26\%$** ($10{,}217/19{,}551$) of upper triangle across all $q \ge 2$ | Inverse Frobenius + Cartier–Pellet ($5v-u < 2$ in char 3) + double-cusp $\mathrm{PGL}_2(\theta=0)$ ($5v+2u > 3$) + fourth-moment $K_4$ breach (area $1/6384$) + Sawin (2024) + Chen (2026); **Zero-Paper-17** | `[PP][PY-CERT][LEAN-UNCOND]` [`hexagon:2612.03481v2`](https://hexagonmath.org/abs/2612.03481v2) (public `v2` = receipt `v4`), Zenodo [`10.5281/zenodo.25573704`](https://doi.org/10.5281/zenodo.25573704) (Concept [`10.5281/zenodo.25242478`](https://doi.org/10.5281/zenodo.25242478)) |

*(Note also `Sesame7` on `2026-12-24` in `goldbach-proofs` `#10574` `[LEAN-COND]`: Lean 4.36.0 unconditional short-divisor reduction for GWX polynomial Goldbach at $q \ge 10^{12}$ in all characteristics.)*

---

### 6.3 Exact Specification of the Du–Shen–Wang `v0.6.0` Benchmark (`hexagon:2612.03481v2`)

Because [`hexagon:2612.03481v2`](https://hexagonmath.org/abs/2612.03481v2) anchors this repository's benchmark position, its exact verification boundaries (recorded in [`claim_ledger.md`](../../paper/all-finite-fields-twin-goldbach/claim_ledger.md) and [`VERIFICATION.md`](../../paper/all-finite-fields-twin-goldbach/VERIFICATION.md)) are summarized below:

1. **Public vs. Receipt Version Lineage:** Pre-publication receipts `v1` (`2026-12-17`, 20 pp., Zenodo `v0.4.0` [`25332635`](https://doi.org/10.5281/zenodo.25332635)) and `v2` (`2026-12-17`, 38 pp., Zenodo `v0.5.0` [`25333904`](https://doi.org/10.5281/zenodo.25333904)) were revised prior to public posting $\to$ public `2612.03481v1` = receipt `v3` (`2026-12-20`, 53 pp.) $\to$ public **`2612.03481v2`** = receipt **`v4`** (`2026-12-23`, 55 pp. EN / 47 pp. ZH, GitHub release `v0.6.0`, Zenodo [`10.5281/zenodo.25573704`](https://doi.org/10.5281/zenodo.25573704)).
2. **Unconditional Lean 4.36.0 Audit (`[LEAN-UNCOND]`):**
   - `FullPaper11.zip` (`Article.theorem_1_1` & `Article.theorem_1_1_explicit`): **2,224** modules, **77,539** audited declarations, zero external analytic axioms, zero `sorry`/`admit`/`native_decide`, strictly `{propext, Classical.choice, Quot.sound}`, replayed via `leanchecker` in a fresh kernel environment.
   - Companion archives: `lemma32/` (24 modules, 237 declarations for the averaged second moment with fixed product data) and `AdditionalProofs.zip` (218 modules, 3,059 declarations verifying Proposition 2.6 and Theorem 1.3(4) hyperbola cancellation over $10{,}217/19{,}551 = 52.26\%$ of the upper triangle, exact area $10{,}217/39{,}102$).
3. **Exact Field-Order Partition (Zero-Paper-17 vs. Working Draft):**
   - **Lean-verified & Zero-Paper-17 (`v0.6.0`):** Exact $E(q) = 0$ ($1 + o_q(1)$) for all $q = 2^a \ge 2$, all $q = 3^a \ge 3$, all odd $q \ge 1087$, and $q = 625$. Remaining **189** odd prime powers ($178$ primes in $[5, 1069]$ plus $11$ proper powers $\{25, 49, 121, 125, 169, 289, 343, 361, 529, 841, 961\}$) satisfy uniform two-sided relative error $E(q) \le 0.00389$ ($>99.611\%$ precision; zero-automorphic $E(q) \le 0.016477$; 8-box existence $\ge 0.263842$), with $E(5^a) \le 0.000206$ and $E(7^a) \le 0.000543$.
   - **Unformalized Working Draft (`QSSXHH`, Dec 17–19):** Achieves Zero-Paper-17 tightening $E(q) \le 0.002154$ ($E(5^f) \le 0.00001190$, $E(7^f) \le 0.00007229$) and—conditionally on unrefereed Manuscript 17 (`DIAG709`)—pushes exact $E(q) = 0$ down to $q \ge 709$ (clearing $56$ fields and leaving **133** fields, hitting a certified single-fiber No-Go cliff at $q = 701$).

---

## 7. Honest Remaining Open Frontier (as of `2026-12-24`)

| Frontier Axis | Over $\mathbb{F}_q[T]$ (Fixed $q$, Large $n$) | Over $\mathbb{Z}$ |
|---|---|---|
| **Binary Goldbach ($1+1$) Pointwise Existence** | **SOLVED** unconditionally for every fixed $q \ge 2$ (`hexagon:2612.03481v2`, `[LEAN-UNCOND]`) | **OPEN** — unresolved even under Alpöge's Nov 2026 Lean-verified Dirichlet GRH ($E(X) = 0$ unreached) |
| **Exact Hardy–Littlewood Asymptotic ($1+o(1)$)** | Open only on the **$189$ small odd prime powers** $q < 1087$, $p \ge 5$, $q \ne 625$ (where $E(q) \le 0.00389$, $E(5^a) \le 0.000206$, $E(7^a) \le 0.000543$ already hold; $133$ fields if Paper 17's `DIAG709` is accepted) | **OPEN** (conditional only on uniform Ratios Conjecture $\mathrm{RC}_D(\omega_D)$ + GRH, `arXiv:2611.18825v1`) |
| **Cofactor / Additive-Perturbation Gap** | Superseded by full $1+1$ existence; unconditional polylog cofactor at $K=14$ via Weil RH | Bridging Linnik $K = 3 \to 0$, $(1+\alpha)$ from $1.664 \to 1$, and polylog cofactor $K = 14 \to 0$ (blocked at $K \le 2$ by diagonal collapse) |
| **Operator-Norm & Geometric Frontiers** | Full exponential unweighted $\|K_h\|_{\mathrm{op}} \ll q^{(1/2-\delta)n}$ (currently $q^{n/2}n^{-1/2+\varepsilon}$, `2612.02853v1`); exception-free shifted-prime cancellation on non-flat Cartier slices $h_2 \ne 0$ (`2612.02854v1`); remaining hyperbola symmetric core (area $4{,}667/19{,}551$); global $\mathrm{Kl}_3$ short-window/low-gcd/$P_2=P_2'$ provisos | Elliott–Halberstam ($\theta = 1-\varepsilon$, current unconditional $5/8-\varepsilon$); moving-reflection rough Möbius cancellation $\sum_{p < N}\mu(N-p)\mathbf{1}_{P^-(N-p) > N^\eta}$; Ratios Conjectures |
| **Formalization & Peer-Review Frontier** | Formalizing function-field $\mathrm{GL}_2(\mathbb{F}_q[T])$ Kuznetsov / Drinfeld–Lafforgue temperedness in Lean 4 (isolated in `goldbach-proofs` `#13746`) and peer review of the late-2026 preprints | Human-refereed journal publication of Alpöge's RH/Dirichlet GRH proof, late-2026 determinant-moment Chowla/HLC preprints (`2610.20242v2`, `2611.28392v1`, `2612.15815v1`), and independent audits of unrefereed Hexagon sub-square-root $E(X)$ preprints (`2612.05348v2`) |
