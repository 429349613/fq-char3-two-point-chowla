# Survey 06: Certified Obstruction Firewall, Multi-Platform Retractions, Errata & Internal Ledger Reconciliation

- **Verification Cutoff:** `2026-12-24 UTC`
- **Target Repository:** [`fq-char3-two-point-chowla`](../../README.md) (Release `v0.6.0`, Zenodo Concept DOI [`10.5281/zenodo.25242478`](https://doi.org/10.5281/zenodo.25242478), `v0.6.0` DOI [`10.5281/zenodo.25573704`](https://doi.org/10.5281/zenodo.25573704))
- **Scope:** Mandatory pre-flight dead-end firewall (`FW-01`–`FW-17`), verified multi-platform retraction/withdrawal/deletion registry (`arXiv`, `Hexagon Math`, `Zenodo`), audited literature/forum errata and metadata-collision traps, and non-invasive internal repository ledger reconciliation.
- **Epistemic Tags:**
  - `[T]` — Rigorously proved theorem, exact algebraic identity, or Lean 4 kernel-checked declaration (`{propext, Classical.choice, Quot.sound}` only).
  - `[T*]` — Conditional reduction, unrefereed preprint claim, or theorem carrying explicit open analytic hypotheses.
  - `[N]` — Deterministic, exact zero-float computation (`int` / `Fraction` / cyclotomic arithmetic) serving as a finite witness or counterexample.
  - `[X]` — Certified dead-end, structural no-go theorem, countermodel, or retracted/withdrawn/refuted pipeline.
- **Strict Identifier Discipline:** Platform namespaces `arXiv:`, `hexagon:`, and `zenodo:` are never interchangeable (see §3.2 for active cross-platform ID collisions). Classical RH and Dirichlet GRH over $\mathbb{Z}$ are treated strictly per late-2026 status as machine-verified for $\mathrm{GL}(1)$ Dirichlet $L$-functions only (L. Alpöge, Nov 2026, Lean FRO / Mathlib Initiative kernel-certified; journal peer review pending); **none** of the $\mathbb{F}_q[T]$ theorems in `fq-char3-two-point-chowla` depends on $\mathbb{Z}$-RH/GRH.

---

## Executive Summary

With [`hexagon:2612.03481v2`](https://hexagonmath.org/abs/2612.03481) (`v0.6.0`, receipt `v4`), `Article.theorem_1_1` establishes unconditional uniform existence of both twin primes and binary Goldbach representations over **every** fixed finite field $\mathbb{F}_q[T]$ ($q = p^a \ge 2$) in Lean 4.36.0 (`FullPaper11.zip`, 2,224 modules, 77,539 declarations, zero non-standard axioms), alongside exact $1+o_q(1)$ asymptotics for all $q = 2^a$, $q = 3^a$, $q = 625$, and odd $q \ge 1087$. Any subsequent research sprint—whether attacking the remaining **189 small odd prime powers** ($q < 1087, p \ge 5, q \ne 625$), pursuing exponential saving on the unweighted bilinear factor operator $\|K_h\|_{\mathrm{op}}$ (`hexagon:2612.02853v1`), closing non-flat Cartier slices (`hexagon:2612.02854v1`), or translating $\mathbb{F}_q[T]$ mechanisms toward fixed-even integer Goldbach—operates in a rapidly moving late-2026 preprint ecosystem where four systemic hazards routinely waste compute and corrupt proof chains:

1. **Silent re-entry into refuted proof routes:** Seventeen distinct analytic, spectral, cohomological, and parity-LP barriers (`FW-01`–`FW-17`) already possess exact algebraic no-go proofs or zero-float counterexamples across $\mathbb{F}_q[T]$ and $\mathbb{Z}$.
2. **Active retractions, withdrawals, and deletions:** Between September and December 2026, multiple high-visibility claims on binary Goldbach, twin primes, fixed-residue Bombieri–Vinogradov beyond $1/2$, Hecke ERH, and parity-barrier circumvention were formally withdrawn or deleted (HTTP 410) across arXiv, Hexagon Math, and Zenodo.
3. **Subtle errata, vacuous Lean hypotheses, and metadata traps:** Published landmarks (including Helfgott's ternary Goldbach major-arc Lemma 4.1 and Ramaré's eq. (3.9)), live forum threads (vacuous real-analytic compact-support weights, silent Fejér edits, BKLNW Table 8 gaps), cross-platform ID collisions (`hexagon:2610.00350` vs. `arXiv:2610.00350`; hallucinated `zenodo:25561691` vs. true `zenodo:25186663`), and stale web abstracts (`hexagon:2612.04274v2`) all break naive citation or formalization imports.
4. **Internal snapshot and numbering drift:** Preserving byte-for-byte immutability of published `v0.6.0` Zenodo artifacts requires reconciling historical ledgers (`paper/claim_ledger.md` vs. 19/19 accepted `goldbach.tech` tasks), Hexagon public vs. receipt versions (`v2` vs. `v4`), Lean archive boundaries (`FullPaper11.zip` vs. `lean/OddTwin`), and contributor mirror timestamps non-invasively.

This document serves as the repository's **mandatory pre-flight firewall**: check Parts I–III before launching any proof wave or citing an external preprint, and consult Part IV before interpreting internal ledger status or contributor sub-archives.

### 中文导读

随着 [`hexagon:2612.03481v2`](https://hexagonmath.org/abs/2612.03481)（`v0.6.0`，提交回执 `v4`）在 Lean 4.36.0 中以零自定义公理完成所有固定有限域 $\mathbb{F}_q[T]$（$q = p^a \ge 2$）上孪生素数与二元哥德巴赫无条件一致存在性的形式化验证，当前研究的剩余开放前沿高度聚焦于四类难题：剩余 **189 个小奇素数幂域**（$q < 1087, p \ge 5, q \ne 625$）上的精确渐近 $E(q) = 0$、无权双线性因子算子 $\|K_h\|_{\mathrm{op}}$ 的指数阶节省、非平坦 Cartier 切片（$h_2 \ne 0$）的无例外消去，以及函数域工具向整数固定偶数 $1+1$ 的迁移边界。然而，2026 年末的预印本与形式化生态演进极快，直接启动新攻关或引用外部预印本面临四类高频风险：

1. **重复撞墙已被证伪的路线：** 涵盖仓库核心攻关与小奇域 `Waves S1–S25` 的 17 条已认证死胡同（**`FW-01`–`FW-17`**）均已有确凿的代数禁行定理或零浮点反例。
2. **跨平台撤稿与删档陷阱：** arXiv、Hexagon Math 与 Zenodo 上均存在多篇已被正式撤稿、取代或永久删除（HTTP 410）的哥德巴赫、孪生素数、越过 $1/2$ 的固定剩余类 Bombieri–Vinogradov 及破奇偶障壁声明。
3. **经典文献勘误、空真形式化与元数据碰撞：** 包括 Helfgott 引理 4.1 印刷错误、`hexagon:2610.00350` 与 `arXiv:2610.00350` 编号撞车、二手索引伪造的 `zenodo:25561691`（实为无关脑电仓库）与真 Li–Shen 全局 $1+2$ 档案 `zenodo:25186663` 的混淆、Wakid `v2` 网页旧摘要陷阱，以及 `goldbach-proofs` 论坛中查获的实解析紧支权空真定理、静默编辑与数值表缺口。
4. **仓库内部台账与镜像版本差：** 为严格保持已发布 `v0.6.0` Zenodo 校验和的逐字节不可变性，本文第四部分以非侵入方式统一对账 `paper/claim_ledger.md` 与 `19/19` 已验收 `goldbach.tech` 任务、`2612.03481v2` 公开版与 `v4` 回执、`FullPaper11.zip` 与 `lean/OddTwin` 条件接口、以及 `release_qssxhh/` 和 `release_nap_odd_q_downward/` 的镜像时间差与 `.gitattributes` 换行符提示。

**硬性工作流纪律：** 在开启任何新一轮证明/形式化冲刺或引用任何 2026 年预印本之前，必须先核对本防火墙清单。

---

## Part I: Certified Dead-End & Obstruction Firewall (`FW-01` through `FW-17`)

Every entry below carries status `[X]` backed by an explicit algebraic no-go proof, Lean counterexample, or exact zero-float computation. No sprint may re-propose a blocked target without strictly violating the structural hypothesis that triggers its failure witness.

### 1.1 Master Quick-Reference Index (`FW-01`–`FW-17`)

| Firewall ID | Domain | Blocked / Refuted Target | Decisive Witness / Quantitative Barrier | Primary Authoritative Source |
|---|---|---|---|---|
| **`FW-01`** | Compact Box / Odd-$q$ | `exp295` (`N02`–`N04`), `q_0 = 21.376`, $T^q-T$ shift avoidance | Signed Vaughan counterexamples at $U=V=1$; $(T^q-T)\mid(T^{q^r}-T)$ makes $d_2 \ge q$ vacuous; Landreau `(G2)` hits $\alpha=0$ | [`round4` audit](../../release_nap_odd_q_downward/round4_plus_k01_k02_audit/SUMMARY_AND_AUDIT_REPORT.md) |
| **`FW-02`** | Compact Box / Odd-$q$ | `K01` Paths 1A & 1B, `R06` $(U,V)$-tuning, `(R3)` `34k` ceiling | Path 1A `44k` dead zone & $\frac{104}{3}k < 35k$; Path 1B exact `0` swap & `34k` cap ($q_0 \ge 417.572$); `R06` `0` on `66/66` cells | [`SUMMARY_AND_AUDIT_REPORT.md`](../../release_nap_odd_q_downward/round4_plus_k01_k02_audit/SUMMARY_AND_AUDIT_REPORT.md) |
| **`FW-03`** | Compact Box / Odd-$q$ | `exp320` Landreau + Hölder on real Vaughan Type-II $w_2$ | Clears `359.593` only on `12k` band $[114k,126k]$; leaves `79.5k`-wide uncovered gap $d_b \in (34.5k, 114k)$ | [`SUMMARY_AND_AUDIT_REPORT.md`](../../release_nap_odd_q_downward/round4_plus_k01_k02_audit/SUMMARY_AND_AUDIT_REPORT.md) |
| **`FW-04`** | Operator Norms | `opM_lat` $= (\sqrt{d_{\max,M}}+\sqrt{d_{\max,N}})^2$ (`exp303` `F49`) | $10\times 10$ rank-1 all-ones matrix gives `40.0 < 100.0` ($2.5\times$ failure) | [`HANDOFF_GUIDE.md`](../../release_nap_odd_q_downward/HANDOFF_GUIDE.md) §5.1 |
| **`FW-05`** | Matrix / Spectral | `S43` Rank-1 spike, `0`-`r`-loop `[1^4]`, `+m/2` blowup, calibrated floats | Rank-1 spike kills `sp_det`; `[1^4]` fails on `w_adv`/Hadamard; `+m/2` inflates $q_0 \to 22{,}211.58$; 6 unproved `exp294` floats | [`HANDOFF_GUIDE.md`](../../release_nap_odd_q_downward/HANDOFF_GUIDE.md) §§5.2–5.4 |
| **`FW-06`** | $\mathbb{F}_q[T]$ Reflection | Retracted `Prop 2.11(b)`, sixfold collapse, $K_6$ emptiness | Six thresholds collapse to $5v+2u \le 3$; $K_{2k}$ ($k\ge 3$) empty on $\Delta_{\mathrm{rem}}$; $u+6v=3$ Parseval wall | [`hexagon:2612.03481v2`](https://hexagonmath.org/abs/2612.03481) §2.5, §6.1 |
| **`FW-07`** | $\mathbb{F}_3[T]$ Hayes APs | One-sided / half-degree progression shortcut via Hayes Weil-RH | $\Lambda_{\mathrm{fake}}(F) = 3\,\mathbf{1}_{c_{n-1}(F)=0}\Lambda(F)$ matches $\Lambda$ to $\lfloor n/2\rfloor - T_0$ yet $\Lambda_{\mathrm{fake}}(F)\Lambda_{\mathrm{fake}}(G(F)) \equiv 0$ | [`hexagon:2612.02854v1`](https://hexagonmath.org/abs/2612.02854) Thm 1.1(c), [`verify_s277`](../../python/verify_s277_high_rank_and_uu_f3.py) |
| **`FW-08`** | Spectral / Sphere Var | Fixed-$h$ sphere variance $(\star)$ from $\mathrm{GL}_2(\theta=0)$ + flat eigenfunctions | $8\times 8$ Walsh–Hadamard matrix concentrates $\|\Pi_{\{x_1\}} A e_{x_0}\|_2^2 = \Lambda^2$ on a singleton | [`hexagon:2612.03481v2`](https://hexagonmath.org/abs/2612.03481) Prop 6.7 |
| **`FW-09`** | Unrough Hyperbola | Unrough Cartier deweighting & naive squarefree $H$ Euler identity | Cartier $L^2$ floor $\Omega(n^{-1/2}) \gg n^{-4}$; $H=2T^3+T$ gives $\chi_c = 5\ne 7, 7\ne 9$; $T^n+(T-1)^n$ gives $r+r'=2<n$ | [`hexagon:2612.03481v2`](https://hexagonmath.org/abs/2612.03481) Prop 6.9, [`Prop69RepairedMain.lean`](../../lean/OddTwin/Core/Prop69RepairedMain.lean) |
| **`FW-10`** | Lean & S14 Audits | Fixed-cutoff Lean Prop 2.6 & S14 hostile-audit errata | Reversed intervals `[1,0]`, singleton `(11/20,27/50)`; `AS-Gauss` $\mathbb{F}_{p^r}$ fail; `S5.2-1` $+1/20$ gap; `KUZ` `A3`; `S2R-2` $h=T+1$ | [`ReflectionInterfaces.md`](../../lean/tests/ReflectionInterfaces.md), [`asgauss README`](../../release_nap_odd_q_downward/equal_deg_positivity_and_sprint_audit/asgauss_and_refereed_theorems/README.md) |
| **`FW-11`** | Small Odd-$q$ (`S25-1`) | Uniform $|K_b(M_1,M_2)| \ll q^{-b}$ & `Gap K2` smooth-weight bridge | Unconditional $\Omega(q^{2b/p}/b)$ disproof (`120x` $\mathbb{F}_5$, `672x` $\mathbb{F}_7$); $p=3$ clique $\Omega(q^{b/3}/b)$; `L4706` needs $\theta\le 0.0006d$ | [`S25_1_REPORT.md`](../../release_nap_odd_q_downward/equal_deg_positivity_and_sprint_audit/waves_c1_s25_part2core_naplean_and_synergy/wave_s25/s25_1_kloosterman_sq_spectral_q5_q7/S25_1_REPORT.md) |
| **`FW-12`** | Small Odd-$q$ (`S1–S14`) | Branch-I Cartier towers, `V1/V2` Fourier/LS, $\mathbb{F}_{q^n}^*$ master formula | Rigid $r_{\max}=m/(p-1)$; coherent phase drop locks excess $87/296$ ($T_5$), $153/632$ ($T_7$), $7/22$ ($V_2$); $g\sqrt{n}$ loss (`63.0x`) | [`release_nap_odd_q_downward`](../../release_nap_odd_q_downward/README.md), [`S15_2_REPORT.md`](../../release_nap_odd_q_downward/equal_deg_positivity_and_sprint_audit/dec2026_frontier_transfer/S15_2_REPORT.md) |
| **`FW-13`** | Small Odd-$q$ (`S19/S20`) | $\mathrm{GL}_n(\mathbb{F}_q)$ Iwahori–Hecke (`S19`) & `S20` alien mechanisms `T2`–`T6` | Codim $n-2$ / Steinberg circularity; `T2` $-0.128$ bias; `T3` $+0.30n$; `T4` $q>149$ wall; `T5` $\le 0.015n$; `T6` 40/40 annihilators | [`waves_s19_s20 README`](../../release_nap_odd_q_downward/equal_deg_positivity_and_sprint_audit/waves_s19_s20_small_odd_q/README.md) |
| **`FW-14`** | Dec 2026 Sparks (`S15-2`) | External transfer routes `E1`–`E4` (`2612.04734`, `04483`, `04812`/`29402`, `04011`) | `E1` $Q^{1-1/p}$ loss; `E2` fails $\lambda=+1$/twins; `E3` forces compositeness / GPY $=1$; `E4` $\lambda_0 = \frac{25}{57}a \to 0$ | [`S15_2_REPORT.md`](../../release_nap_odd_q_downward/equal_deg_positivity_and_sprint_audit/dec2026_frontier_transfer/S15_2_REPORT.md) |
| **`FW-15`** | $\mathbb{F}_q[T]$ Parity LP | $\mathcal{T}_5^{\mathrm{surv}}$ rough-sieve & unrough hyperbola parity-LP walls | Explicit $\Delta M(p_1,p_1)=2$ inside $\operatorname{int}(\mathcal{T}_5^{\mathrm{surv}})$ switching on at $u=3/8$; rational Phase-I zero-twin core measures | [`hexagon:2612.03481v2`](https://hexagonmath.org/abs/2612.03481) Rem 6.10–6.11, [`verify_s309`](../../paper/all-finite-fields-twin-goldbach/scripts/verify_s309_hyperbola_oracle.py) |
| **`FW-16`** | Continuous / Moment Sieves | Wakid `2612.06797v1`, Ford–Maynard `2407.14368v1`, Feng `25568515`, Kovacich `2612.05749v1` | $\nu(\mathcal{S}_1)=0$ on $\mathcal{M}_4$ at $a=\frac{21}{250}$; Feng degree floor $\asymp\sqrt{\log T/\log\log T}$; Kovacich subpower $\mu$ non-forcing | [`hexagon:2612.06797v1`](https://hexagonmath.org/abs/2612.06797), [`zenodo:25568515`](https://doi.org/10.5281/zenodo.25568515), [`hexagon:2612.05749v1`](https://hexagonmath.org/abs/2612.05749) |
| **`FW-17`** | Integer $\mathbb{Z}$ Parity Walls | Zero-$1+1$ countermodels (`O1`/`O2`, `SV-54`, `C1-3`, `IP-13..25`, `SP-31..35`, `#11283`/`#13885`/`#13917`) | $\nu(p)=1+\lambda(N-p)$; 6-prime 4-channel swaps; `IP-13..25` & `SP-31..35` blindspots; `#11283` B22 6-cycle; `#13885`/`#13917` witnesses | [`goldbach-proofs` `#11283`](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/11283), [`#13885`](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/13885), [`#13917`](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/13917) |

---

### 1.2 Detailed Specifications: Core `fq-char3-two-point-chowla` Refuted Pipelines (`FW-01`–`FW-10`)

#### `FW-01` — `exp295` (`N02` $U_2^{0\mathrm{fft}}$, `N03` $bd_{S4,0c}$ / $q_0 = 21.376$, `N04` $T^q - T$ Shift Avoidance) `[X]`
- **Exact Failure Witnesses:**
  - `N02`: Real signed Vaughan weights at $U = V = 1$ and $u = n/16$ directly refute the claimed universal $U_2$ upper bound.
  - `N03`: Independent counterexample at $U = V = 1$ refutes both $bd_{vD,0c}$ and $bd_{S4,0c}$ (invalidating the claimed $q_0 = 21.376$ threshold) even under coarse $U_2 = L$.
  - `N04`: Because $(T^q - T) \mid (T^{q^r} - T)$ holds identically for every $r \ge 1$, one has $\deg(F \bmod (T^q - T)) \le q - 1 < d_2$ whenever $d_2 \ge q$, rendering the shift-avoidance premise vacuous and unrestored; moreover, Landreau's inequality on `(G2)` hits Perron–Frobenius saving $\alpha = 0$.
- **Authoritative Sources & Required Bypass:** `round4/DAG19_review.tsv` (`N02`–`N04`), `assault_A_B_exact_audit.py` (`A1`–`A3`), and [`round4_plus_k01_k02_audit/SUMMARY_AND_AUDIT_REPORT.md`](../../release_nap_odd_q_downward/round4_plus_k01_k02_audit/SUMMARY_AND_AUDIT_REPORT.md). **Bypass:** Use `round4/Outer.md` O2 (pointwise-in-$H$, projection-free operator reduction achieving $\le q^{-18k + o(n)}$ across all `66` compact-box cells, backed by 91 compiled Mathlib Lean 4.36.0 theorems).

#### `FW-02` — `K01` Paths 1A & 1B, `R06` $(U, V)$-Tuning, and the `(R3)` `34k` Squared-Saving Ceiling `[X]`
- **Exact Failure Witnesses:**
  - **Path 1A ($Q = PA$ dispersion + Sawin–Shusterman — Triple No-Go):** Leaves a `44k`-wide dead zone $a \in (104k, 148k)$ where neither $PA$ nor $PC$ reaches $2b = 296k$ (40/66 cells); even at optimal $a^* = \frac{652}{3}k$ with **zero** Betti cost, the maximum squared saving is $\frac{104}{3}k \approx 34.667k < 35k$, stalling at $q_0 = 371.820 > 359.593$; incorporating Sawin–Shusterman Betti cost $2^{Y_2}$ ($Y_2 = 252k$) explodes the threshold to $q_0 \ge 57{,}357$.
  - **Path 1B ($S_{\mathrm{deep}}$ cross-modulus $E$ swap & `(R3)` ceiling):** Additive Fourier swapping inverts back to $M_{PB}$ with **exact $0$ saving**; `JointTest.md` §6 proves every `(R3)` single-character Hayes–Weil argument is capped at **`34k`** squared saving ($q_0 \ge 417.572 > 359.593$), while Betti factor $2^{182k}$ explodes $q_0 \ge 9{,}931$.
  - **`R06` $(U, V)$-Invariance:** On the compact box ($n = 400k$), corner $(e, c, j) = (182k, 218k, 36k)$ exhibits saving **`0`** across **all `66/66` cells**, completely invariant under $(U, V)$-tuning (even at $U = V = 0$), whereas crossing $q_0 < 359.593$ requires `35k` squared saving (`36k` for $q_0 < 299$).
- **Authoritative Sources & Required Bypass:** [`SUMMARY_AND_AUDIT_REPORT.md`](../../release_nap_odd_q_downward/round4_plus_k01_k02_audit/SUMMARY_AND_AUDIT_REPORT.md), `k01_funnel_and_k02_audit.py`, and `assault_A_B_exact_audit.py` (`B1`). Crossing $q_0 < 359.593$ strictly requires genuine multi-character or deep phase cancellation outside `(R3)`.

#### `FW-03` — `exp320` (Landreau + Hölder on Real Vaughan Type-II Weight $w_2$, `79.5k` Uncovered Gap) `[X]`
- **Exact Failure Witness:** On the worst compact-box cell $(37, 37)$ ($m = 104k$, $Y_2 = 252k$, target $\alpha \ge 35k$), `exp320`—even in the idealized $r \to \infty$ limit with zero Stirling cost—clears $q_0 < 359.593$ **only** on the narrow `12k` interval $d_b \in [114k, 126k]$, turning worse than trivial ($\alpha \le 0$) for all $d_b \le 84k$. Meanwhile, `Mixed.md` (Type I) stops at $s \le 34.5k$ ($16.5k$ on $(42, 32)$), leaving a **`79.5k`-wide uncovered Vaughan Type-II gap** $d_b \in (34.5k, 114k)$.
- **Authoritative Sources & Required Bypass:** `assault_A_B_exact_audit.py` (`A0`, `B2`) inside [`release_nap_odd_q_downward`](../../release_nap_odd_q_downward/round4_plus_k01_k02_audit/SUMMARY_AND_AUDIT_REPORT.md). Do not splice `exp320` onto `round4` O2 or $M_{PB}$.

#### `FW-04` — `opM_lat = (\sqrt{d_{\max,M}} + \sqrt{d_{\max,N}})^2` (`exp303` `F49`) `[X]`
- **Exact Failure Witness:** Direct counterexample on the $10 \times 10$ rank-1 all-ones matrix $J_{10}$: the claimed formula evaluates to $(\sqrt{10} + \sqrt{10})^2 = 40.0 < 100.0 = \|J_{10}\|_{\mathrm{op}}^2$ (failing by a factor of $2.5\times$).
- **Authoritative Sources & Required Bypass:** [`release_nap_odd_q_downward/HANDOFF_GUIDE.md`](../../release_nap_odd_q_downward/HANDOFF_GUIDE.md) §5.1. **Permanently banned everywhere**; replace with `herm_schatten_tower` or zero-square $4/6$-cycle trace bounds.

#### `FW-05` — `S43` Rank-1 Spike, `0`-`r`-Loop `[1^4]` Universality, `+m/2` Uncentered Blowup & Calibrated Floats `[X]`
- **Exact Failure Witnesses:**
  - `S43` Rank-1 spike (`exp293`/`exp298`): Destroys $Q_2$ equidistribution (`(1/nX + 1/nY)||V_r||_F^4` and `sp_det`).
  - `0`-`r`-loop cross-$P$ `[1^4]` formulas (`exp309` `S23`–`S25`): Refuted on general Rank-1, adversarial `w_adv`, and Hadamard matrices.
  - Uncentered `+m/2` term: Inflates the 54-cell Betti threshold to $q_0 = 22{,}211.58$.
  - Calibrated floats (`exp294`): Six empirical multipliers (`3.2`, `1.25`, `1.85`, `1.50`, `0.80`, `1.35`) have no rigorous derivation.
- **Authoritative Sources & Required Bypass:** [`HANDOFF_GUIDE.md`](../../release_nap_odd_q_downward/HANDOFF_GUIDE.md) §§5.2–5.4, `DAG19_review.tsv` (`N13`, `N17`, `N18`). Use `Dual-Gram`, `Q+P`, or 4-tuple $\operatorname{Tr}(U_r^4)$ with zero calibrated floats.

#### `FW-06` — Retracted `Prop 2.11(b)`, Sixfold Reflection Collapse & $K_6$ Emptiness `[X]`
- **Exact Failure Witnesses:**
  - On the residual pocket $\Delta_{\mathrm{rem}} = \{1/3 \le u \le v \le \min(4u - 1, (3-2u)/5)\}$ (area $1/231$), six independent analytic reflection thresholds collapse identically to $W = 5v + 2u - 3 \le 0$.
  - An exact arithmetic-progression fourth-moment identity together with an explicit adversarial weight $\alpha_{\mathrm{adv}}$ locks arbitrary-weight reflection strictly to $\tau \le \min(a, 2H)$.
  - All higher-moment reflection windows ($K_{2k}$, $k \ge 3$—specifically $K_6$, certified across 3,432 178-variable $\mathbb{Q}$-LPs in `verify_s308_scout13_master.py`) are **empty** on $\Delta_{\mathrm{rem}}$.
  - The boundary $u + 6v = 3$ is locked by modulus-wise Parseval $2(a + H) - R_0$ even when restricted to semiprimes $P_1 P_2$.
- **Authoritative Sources & Required Bypass:** [`hexagon:2612.03481v2`](https://hexagonmath.org/abs/2612.03481) §2.5 (Prop 2.9), §6.1 (Rem 6.3), and [`paper/all-finite-fields-twin-goldbach/claim_ledger.md`](../../paper/all-finite-fields-twin-goldbach/claim_ledger.md). `Prop 2.11(b)` is permanently purged; breaching $5v + 2u = 3$ requires the multiplicative $K_4$ rough-denominator bootstrap (`Theorem 6.2`, excising $\Delta_{\mathrm{breach}}^*$ of exact area $1/6384$).

#### `FW-07` — Hayes Weil-RH Zero-$1+1$ Countermodel $\Lambda_{\mathrm{fake}}$ `[X]`
- **Exact Failure Witness:** Over $\mathbb{F}_3[T]$, the non-negative function
  $$\Lambda_{\mathrm{fake}}(F) := 3\,\mathbf{1}_{c_{n-1}(F) = 0}\,\Lambda(F)$$
  matches $\Lambda(F)$ in **every** arithmetic progression of modulus degree $\le \lfloor n/2 \rfloor - T_0$ up to $O(n 3^{-n/2})$ (satisfying all Hayes Weil-RH equidistribution tests to the square-root barrier), yet satisfies $\Lambda_{\mathrm{fake}}(F)\Lambda_{\mathrm{fake}}(G(F)) \equiv 0$ identically for $h = T^{n-1}$ ($\lambda_0 = 1$) and $h = 2T^n + T^{n-1}$ ($\lambda_0 = -1$). Consequently, every short-divisor kernel of level $\le \lfloor n/2 \rfloor - T_0$ suffers $\mathbb{E}[U_{\mathrm{fake}}(F) U_{\mathrm{fake}}(G(F))] = -\mathfrak{S}(h) + O(3^{-c T_0})$.
- **Authoritative Sources:** [`hexagon:2612.02854v1`](https://hexagonmath.org/abs/2612.02854) Theorem 1.1(c) (§3) and [`python/verify_s277_high_rank_and_uu_f3.py`](../../python/verify_s277_high_rank_and_uu_f3.py) (`71,499` exact zero-float checks, `0` failures). Permanently kills all one-sided or half-degree progression shortcuts to $1+1$.

#### `FW-08` — Walsh–Hadamard Spectral Obstruction (`Prop 6.7`) `[X]`
- **Exact Failure Witness:** For any normal operator $A$ possessing Ramanujan eigenvalues $|\lambda_k| \le \Lambda$ and maximally flat eigenfunctions $|\varphi_k(x)|^2 = 1/N$, choosing $\lambda_k = \Lambda \operatorname{sgn}(\varphi_k(x_0)\overline{\varphi_k(x_1)})$ concentrates the entire spectral energy onto a single point:
  $$\|\Pi_{\{x_1\}} A e_{x_0}\|_2^2 = \Lambda^2,$$
  realized concretely over $\mathbb{Z}$ by the $8 \times 8$ Walsh–Hadamard matrix.
- **Authoritative Sources:** [`hexagon:2612.03481v2`](https://hexagonmath.org/abs/2612.03481) §6.4 Proposition 6.7 and Lean module `ExactIdentities`. Proves that $\mathrm{GL}_2(\theta = 0)$ Ramanujan eigenvalues combined with eigenfunction sup-norm flatness cannot alone prove fixed-$h$ restricted sphere variance saving $(\star)$.

#### `FW-09` — Unrough Cartier Deweighting ($\Omega(n^{-1/2}) \gg n^{-4}$) & Naive Squarefree-$H$ Counterexamples (`Prop 6.9`) `[X]`
- **Exact Failure Witnesses:**
  - **Cartier deweighting floor:** Deweighting modulo $I_j = (\operatorname{lcm}_{\deg L \le j} L)^p$ hits a sharp $L^2$ error floor $\Omega(n^{-1/2})$, strictly larger than the $n^{-4}$ precision required by the unrough hyperbola sum $U_n(H)$, because the near-diagonal band $0 \le e_2 - e_1 < \sqrt{n}$ carries $\Theta(n^{3/2} q^n)$ mass.
  - **Squarefree $H$ Euler-characteristic failures:** Squarefreeness of $H$ does **not** suffice for universal 4-variable Euler-characteristic formulas or Betti-base bounds on $U_{n, e_1, e_2}$:
    1. Squarefree cubic $H = 2T^3 + T$ yields $(-1)^3 \chi_c(U_{3,0,0}, \mathcal{L}) = 5 \ne 7$ and $(-1)^3 \chi_c(U_{3,1,1}, \mathcal{L}) = 7 \ne 9$;
    2. Squarefree $H = T^n + (T-1)^n$ yields $r(F) + r(H - F) = 2 < n$.
- **Authoritative Sources:** [`hexagon:2612.03481v2`](https://hexagonmath.org/abs/2612.03481) §6.5 Proposition 6.9 & Remark 6.10, [`paper/all-finite-fields-twin-goldbach/scripts/verify_s309_hyperbola_oracle.py`](../../paper/all-finite-fields-twin-goldbach/scripts/verify_s309_hyperbola_oracle.py), and [`lean/OddTwin/Core/Prop69RepairedMain.lean`](../../lean/OddTwin/Core/Prop69RepairedMain.lean). Any universal Betti-base bound on the unrough core requires transversality hypotheses strictly stronger than squarefreeness of $H$.

#### `FW-10` — Fixed-Cutoff Lean Prop 2.6 Reflection Interface & Wave S14 Hostile-Audit Errata `[X]`
- **Exact Failure Witnesses:**
  1. **Lean fixed-cutoff Prop 2.6 interface:** The former fixed-$\kappa$ reflection interface was refuted by reversed empty intervals `[1, 0]` and the singleton window `(11/20, 27/50)` at $\kappa = 7/20$, where averaged discrepancy is $\ge n^{-2} q^{-0.225n} \gg q^{-0.24n}$ (repaired via ordered-box / compact product weights `Article26.proposition26`).
  2. **`AS-Gauss` non-prime $\mathbb{F}_{p^r}$ failure:** The Frobenius identity $f_{x^p} = f_x$ fails over non-prime extensions $\mathbb{F}_{p^r}$ ($r \ge 2$) unless the base additive character $\psi_0$ is explicitly $\operatorname{Frob}_p$-invariant (`30/60` failures over $\mathbb{F}_9$, `24/60` over $\mathbb{F}_{25}$).
  3. **`S5.2-1` main-term error:** The naive main term $q^{y_0}/\varphi(M)$ was refuted at $(2/5, 3/4)$ with a $+1/20$ gap (repaired to $q^{y_0}/|M|$ and margin `1/16 -> 1/40`).
  4. **`KUZ-Th(Q_0)` `Lemma A3` shift bug:** Claimed identity failed at prime-square modulus $T^2$ ($\mathrm{Kl}_{T^2}(T^2, 1) = 0 \ne q\,\mathrm{Kl}_T(1, 1)$); subsequently repaired.
  5. **`S2R-2` Schur compression:** Fails for non-constant shifts $h$ (`39/39` failures at $h = T + 1$) and whenever $\det H_w = 0$.
- **Authoritative Sources:** [`lean/tests/ReflectionInterfaces.md`](../../lean/tests/ReflectionInterfaces.md) and [`asgauss_and_refereed_theorems/README.md`](../../release_nap_odd_q_downward/equal_deg_positivity_and_sprint_audit/asgauss_and_refereed_theorems/README.md) (`S14-2`, `S14-3`).

---

### 1.3 Detailed Specifications: Small Odd-$q$ Sprint Structural Kills (`FW-11`–`FW-14`)

#### `FW-11` — `S25-1` Unconditional $\Omega(q^{2b/p}/b)$ Disproof & `Gap K2` Smooth-Weight Wall `[X]`
- **Exact Failure Witnesses:**
  - **Unconditional disproof of uniform $|K_b(M_1, M_2)| \ll q^{-b}$ (`S25-1b`):** For every odd prime $p \ge 3$ and every degree $b \equiv 0, 1 \pmod p$,
    $$N_{\mathrm{hit}}(T^2, (T+1)^2) \ge \#\{B = B_0^p + T B_1^p \text{ irreducible}\} = \Omega\!\left(\frac{q^{2b/p}}{b}\right)$$
    (verified concretely as a **`120x`** violation at $\mathbb{F}_5, b = 6$ and **`672x`** at $\mathbb{F}_7, b = 8$). In characteristic $p = 3$, the zero-second-derivative clique $B'' = 0$ blows up the off-diagonal operator norm to $\|K_b^{\mathrm{irr}} - \mathrm{diag}\|_{\mathrm{op}} \ge \Omega(q^{+b/3}/b)$.
  - **`Gap K2` smooth-weight bridge blocked for `cor:odd-smooth`:** `L4706` requires smoothness threshold $\theta \le 0.0006 d$, whereas `K_b^{rat}` caps $\delta \le 0.044 n$ ($0.25\%$ of $x$ at $v = 0.50$), short boxes capture $\le 4.7\%$ of variance, and iterating to $S_{k+1}$ inflates $n_M$ by $q^{2(k-1)b}$. Companion audit `C1-5` simultaneously retires $H$-averaged $M_2$ and split $U_L^p$.
- **Authoritative Source:** [`S25_1_REPORT.md`](../../release_nap_odd_q_downward/equal_deg_positivity_and_sprint_audit/waves_c1_s25_part2core_naplean_and_synergy/wave_s25/s25_1_kloosterman_sq_spectral_q5_q7/S25_1_REPORT.md).

#### `FW-12` — Branch-I Cartier Towers (`DE-FQ-102`), `V1/V2` Fourier/LS (`DE-FQ-104`) & $\mathbb{F}_{q^n}^*$ Master Formula (`DE-FQ-107`) `[X]`
- **Exact Failure Witnesses:**
  - **Branch-I rigid ceiling (`DE-FQ-102`):** Locked strictly at $r_{\max} = m/(p - 1)$; neither Cartier towers, $p^e$-Hasse–Schmidt lifts, nor moving $Q^p \mid K$ inside the sum can surpass $m/(p - 1)$.
  - **`V1/V2` Fourier / Large Sieve (`DE-FQ-104`):** Dropping the coherent $\psi_E(-a c_E)$ phase locks excess ratios at $87/296$ on $T_5$, $153/632$ on $T_7$, and $7/22$ on $V_2$, even when equipped with the optimal $Q^3 + N$ large sieve (`arXiv:2612.04734v2`).
  - **Single-group $\mathbb{F}_{q^n}^*$ master formula (`DE-FQ-107`):** Incurs an unavoidable $g\sqrt{n}$ loss (`63.0x` at $q = 5, n = 100$) even under an idealized $F(z) = 1$ Parseval oracle.
- **Authoritative Sources:** `OBSTRUCTION_ATLAS_S1_S14.md` inside [`release_nap_odd_q_downward`](../../release_nap_odd_q_downward/README.md) (`DE-FQ-102`, `104`, `106`, `107`) and [`S15_2_REPORT.md`](../../release_nap_odd_q_downward/equal_deg_positivity_and_sprint_audit/dec2026_frontier_transfer/S15_2_REPORT.md) (`E1`).

#### `FW-13` — `Wave S19` ($\mathrm{GL}_n(\mathbb{F}_q)$ Iwahori–Hecke) & `Wave S20` Structural Kills (`T2`–`T6`) `[X]`
- **Exact Failure Witnesses:**
  - **`Wave S19` (Coxeter–Bruhat Iwahori–Hecke):** Killed by the **Codimension $n - 2$ No-Go** together with the **Exact Near-Steinberg Circularity Theorem** on $(2, 1^{n-2}) / (1^{n-2})$.
  - **`Wave S20` `T2`–`T6`:**
    - `T2`: Quadratic-pullback slice $\{F((T - a)^2)\}$ exhibits permanent negative Chowla bias ($\approx -0.128$ at $m = 3$), refuting arbitrary $n/2$-dimensional linear-slice Chowla.
    - `T3`: $(G_0, G_1)$ spectrum obeys Marchenko–Pastur bulk with a unique linear maximum leaving a $+0.30 n$ deficit.
    - `T4`: Halfway ODE reduces identically to single-modulus $\operatorname{Frob}_5^{-1}$ shifted Burgess; even granting Weil RH requires $H_2(0.20)/\log_2 q < 0.10 \iff q > 149$ (cannot reach $q = 5, 7$).
    - `T5`: $\mathrm{SL}_2(\mathbb{F}_5[T^5])$ Wronskian rigidity caps savings at $\le 0.015 n$.
    - `T6`: Sihan Chen's `hexagon:2612.02251v1` `Lemma proj` admits a $\ge 4$-dimensional annihilator for `40/40` irreducibles in $\mathcal{P}_3(\mathbb{F}_5)$, while Newton–Trace Hankel leaves $5^{5n/6}$ inflation.
- **Authoritative Source:** [`waves_s19_s20_small_odd_q/README.md`](../../release_nap_odd_q_downward/equal_deg_positivity_and_sprint_audit/waves_s19_s20_small_odd_q/README.md) (`S20_ALIEN_MECHANISMS_REPORT.md` §§3–4).

#### `FW-14` — `Wave S15-2` December 2026 External Sparks (`E1`–`E4`) `[X]`
- **Exact Failure Witnesses:**
  - `E1` (`arXiv:2612.04734v2`): $X^p$ loses $Q^{1 - 1/p}$ (`0.8` exponent at $p = 5$), reinforcing `DE-FQ-45`; $X^2 + h$ loses $Q^{1/2}$.
  - `E2` ([`hexagon:2612.04483v1`](https://hexagonmath.org/abs/2612.04483), Everglaise): The bound $|A \bmod \pi| \le (|\pi| + 1)/2$ fails uniformly on $\lambda = +1$, twin primes ($|\pi| - 2$), Cartier slices, and $\mathcal{T}_5^{\mathrm{surv}}$.
  - `E3` ([`hexagon:2612.04812v1`](https://hexagonmath.org/abs/2612.04812), Pouly + [`arXiv:2612.29402v1`](https://arxiv.org/abs/2612.29402), Richter–Teräväinen): Pouly's identity forces compositeness on $y(y+1) = D_i r_i$ whenever $\deg D_i > \deg r_i$; the Richter–Teräväinen GPY majorant evaluates identically to $1$ on rough primes and even-$\Omega$ composites.
  - `E4` ([`hexagon:2612.04011v1`](https://hexagonmath.org/abs/2612.04011), Wroński App. D): Exceptional-set saving $\lambda_0 = \frac{25}{57} a \to 0$ as $a \to 0$, giving zero pointwise saving for single $N$ or $q = 5, 7$.
- **Authoritative Source:** [`S15_2_REPORT.md`](../../release_nap_odd_q_downward/equal_deg_positivity_and_sprint_audit/dec2026_frontier_transfer/S15_2_REPORT.md).

---

### 1.4 Detailed Specifications: Parity-LP, Continuous Sieve, Degree-Floor & Integer Countermodel Walls (`FW-15`–`FW-17`)

#### `FW-15` — $\mathbb{F}_q[T]$ Rough-Sieve & Unrough Hyperbola Parity-LP Witnesses `[X]`
- **Exact Quantitative Certificates:**
  - **Rough-sieve barrier on $\mathcal{T}_5^{\mathrm{surv}}$:** At discretization $D = 200$ ($59 \times 58$ rough multisets, all parts $\ge 0.24$), an explicit rank-2 perturbation $\Delta M = \phi_1 \otimes \phi_2 + \phi_2 \otimes \phi_1$ achieves $\Delta M(p_1, p_1) = 2 \ne 0$, vanishes identically on all unsigned marks $\le 1/2$, on all minimal-prime deletions, and on every deleted signed pair outside the interior cell $[\frac{76}{200}, \frac{77}{200}] \times [\frac{88}{200}, \frac{89}{200}] \subset \operatorname{int}(\mathcal{T}_5^{\mathrm{surv}})$. The parity barrier switches on sharply at $u = 3/8$.
  - **Unrough hyperbola core:** Exact rational Phase-I simplex measures yield zero twin primes while matching the lower triangle, hyperbola wings, $6/7$ strip, and Cartier regions identically.
- **Authoritative Sources:** [`hexagon:2612.03481v2`](https://hexagonmath.org/abs/2612.03481) Remarks 6.10–6.11 and [`verify_s309_hyperbola_oracle.py`](../../paper/all-finite-fields-twin-goldbach/scripts/verify_s309_hyperbola_oracle.py) (`228,368` exact cyclotomic & parity-LP checks, `0` failures).

#### `FW-16` — Continuous Sieve Extremal Walls (`Wakid`, `Ford–Maynard`), Cofactor-Moment Degree Floor (`Feng`) & Subpower Möbius Non-Forcing (`Kovacich`) `[X]`
This unified sieve-obstruction wall combines four sharp abstract barriers governing both continuous models and discrete prime-pair detection:
1. **Wakid continuous sieve extremal walls ([`hexagon:2612.06797v1`](https://hexagonmath.org/abs/2612.06797), Dec 23, 2026) & Ford–Maynard ([`arXiv:2407.14368v1`](https://arxiv.org/abs/2407.14368)):**
   - In the continuous model $\mathcal{M}_K(a, c)$ ($\Delta 1 = \Delta \mu = \Delta A_j(g) = 0$ for $j < K$, avoiding subset sums in $[c, 1-c]$), Theorem 1.1 establishes exact minimum prime mass $\min \nu(\mathcal{S}_1) = [1 - 2D_4]_+$ on $\mathcal{M}_4$, and **Corollary 6.5 permits $\nu(\mathcal{S}_1) = 0$ identically** at $a = 21/250$, $c \in [0.4892, 1/2)$.
   - On $\mathcal{M}_5$ with signed double-mark constraint $\Delta(\mu A_2(1)) = 0$ (Theorem 7.1), $\min \nu(\mathcal{S}_1) = 1 - 4D_5$ for $c \le 3a$.
   - The single-mark weight $G = \frac{1-\mu}{2}(1 - B_b/2) \le \mathbf{1}_{\mathcal{S}_1}$ gives model constant $C_{a,b} > 50/99$ on $a \in [21/250, 1/9]$, but transferring to fixed even $N$ leaves the **open** joint discrete error condition $2E_N(1) - 2E_N(\mu) - E_N(B_b) + E_N(\mu B_b) \ge -200/99$ (and on $N^{1/5}$-rough support exposes $-\frac{1}{2}T_b$ triprimes).
   - Complemented by Ford–Maynard (`arXiv:2407.14368v1` Thms. 2.1–2.3): for every Type I level $\gamma < 1$, there exists $\nu_0(\gamma) > 0$ such that any Type II range of width $\nu \le \nu_0(\gamma)$ admits bounded non-negative sequences with $a_p = 0$ for all primes.
2. **Yuqi Feng cofactor-moment degree threshold ([`zenodo:25568515`](https://doi.org/10.5281/zenodo.25568515), Concept `25568514`, Dec 23, 2026):**
   - For polynomial minorants $P(x, y) + J(n)U(y) + J(m)V(x)$ of degree $k$ built from cofactor moments on typical affine sum/difference lines $n + m = b$, the sharp prime-pair detection threshold is
     $$k \asymp R = \sqrt{\frac{\log T}{\log\log T}}.$$
   - For any degree $k \le c R$, almost all lines admit non-negative reweightings that **delete or double** prime pairs while matching all moments up to degree $k$ and all small-modulus residue classes identically.
3. **Joshua Kovacich subpower Möbius non-forcing ([`hexagon:2612.05749v1`](https://hexagonmath.org/abs/2612.05749), Dec 22, 2026):**
   - Resolves the open question following Proposition B' of Reichardt ([`hexagon:2612.01296v1`](https://hexagonmath.org/abs/2612.01296)): for bounded sequences $0 \le a_n \le 2$ enjoying level of distribution $x^\nu$ for **every** $\nu < 1$, **no subpower Möbius cancellation threshold forces primes**, whereas any fixed power level $x^\alpha$ ($\alpha > 0$) does.
   - Reinforced by Yi Yu ([`zenodo:24908337`](https://doi.org/10.5281/zenodo.24908337), hard no-go up to $\sqrt{N}\exp(-B(\log\log N)^2)$ for joint ordinary and $\lambda$-twisted divisor tests) and yong Li ([`hexagon:2612.07146v1`](https://hexagonmath.org/abs/2612.07146), Dec 24, 2026, composite reflections saturating degree-normalized three-step path counts $qu, su, sr \to qr$).

#### `FW-17` — Integer Zero-$1+1$ Countermodels & Parity Walls (`O1`/`O2`, `SV-54`, `C1-3`, `IP-13`–`IP-25`, `SP-31`–`SP-35`, `#11283`, `#13885`, `#13917`) `[X]`
Any attempt to transfer $\mathbb{F}_q[T]$ identities (`T1`–`T9`) to fixed-even integer binary Goldbach must simultaneously defeat all five layers of verified integer obstructions:
1. **Classical Selberg–Bombieri & Parity-LP Models (`O1`/`O2`, `SV-54`, `C1-3`, `2026-12-24` Full-Window Thresholds):**
   - `O1`/`O2` (`KillerMax.lean`): $\nu(p) = 1 + \lambda(N - p)$ satisfies all linear statistics and Type I bounds up to $\theta = 1$, forces $f(2\vartheta) = 0$ for every $\vartheta \le 1$, saturates the Chen upper constant $= 2$, and achieves $r_\nu(N) = 0$.
   - `D = 50` rational dual witness ($\Delta M(p_1, p_1) = 2$) & **`SV-54` 6-prime four-channel swaps** ($N = 525{,}672$ and $N = 16{,}080{,}912{,}327{,}750$, matching all four signed channels up to $de \le N^{0.651}$ while dropping the $1+1$ count from $2 \to 0$).
   - `2026-12-24` full-window `[W, W]` threshold: requires $[W, W]/B > 19505/134912 \approx 0.14458$ (unreached: current upper sieve forces $T_2/B < -4.262$ vs. $C_2 = 8.3632$, needing $T_2/B > -8.2186$); atomic marginal transportation achieves $V c_0 / Q < 1$ with **zero** prime pairs across all residue classes mod $d$; dual-cutoff interpolation suffers average normalized negative composite mass $\ge 1.3926$ on a positive proportion of even integers.
   - `C1-3` Pigeonhole Floor Theorem: forces $\gamma \ge 2 + \varepsilon$ for every state-level decoding `Good2`, refuting $K = 13$ polylog cofactor-Goldbach reductions.
2. **Information & Parity Countermodels (`IP-13`–`IP-25`):**
   - `IP-13` & `IP-14`: Single computable $\{0,1\}$-set passing full-prefix relative Bombieri–Vinogradov, matching true primes at every frequency and prefix to arbitrary polylog saving, and hitting the Hardy–Littlewood main term on every large non-target even integer—yet leaving infinitely many rich targets ($r_P(N) \gg N/\log^2 N$) with **zero representations** (408 conditional expectations + 384 CRT densities verified).
   - `IP-15`: On the strict $N^{1/3}$-rough layer ($\Omega \in \{1,2\}$), binary label $\nu_6^\#$ is exact prime-complement, equating all block entropies and mutual informations identically.
   - `IP-16`: Lean 4.36.0 witness at $N = 846$ (`SquarefreeShortDivisorWitness.lean`) matching *every* squarefree divisor count $d \le \sqrt{846}$ with prime-complement ratios $2/3$ vs. $0$.
   - `IP-18` & `IP-19`: Simultaneous ordinary + signed short-divisor blindspots at $N = 20{,}136$ (ordinary $\le 141$, signed $\le 70$) and $N = 60{,}666$ (both $\le 280$; and full $0.45n$ over $\mathbb{F}_2[T]$ at $n = 42, 54, 72$) permitting $0$ vs. $1$ primes.
   - `IP-20`–`IP-22`: 4-point quadratic moment sharp threshold $71/375$; permutation & $\zeta$-RH near-reflection zero-pair tables preserving all prime-power local factors and bare correlations; joint Legendre rows $(431, 823)$ on $N = 60{,}666$ still permitting zero-prime nonnegative reweighting.
   - `IP-23`–`IP-25`: Zero-frequency band $|t| \le 1/(4L)$ carries $\asymp B\log^2 N$; `SV-65` opposite-sign mass $/ B > 3000$; constant-coefficient full-window square sums with $\mathrm{lcm} \le \sqrt{N}/\log^{100} N$ still lose $-(1/2 + o(1))N/(3\log N)$; adaptive multipliers constant on the double $N^{1/80}$-rough layer $U$ still lose $> \frac{1}{4}|U|$ when discarding the square.
3. **Spectral, Beurling & Multiplicative Rigidity Obstructions (`SP-31`–`SP-35`, `ML-09`):**
   - `SP-31`: Layered Beurling generalized-prime barrier—composite-compensated $Z_S(s, \chi) = L(s, \chi)e^{C_\chi}$ (`L1`) satisfies $\pi_S = \pi + O(\log^3 x)$ and Corrádi–Kátai with $r_S(N) = 0$; approximate functional equations hold on finite $t$-windows (`L1'`); exact Selberg-class FE (`L3`) pins $Z$ back to $\zeta$ without exposing parity.
   - `SP-32`: Mod-$N$ Weil explicit-formula diagonal cancellation erases $\mathbf{1}_{2\mid N}$ and $\mathfrak{S}(N)$, producing strictly positive main+Gamma terms on **odd** $N = 1001, 1005$ (true count $0$) and forcing off-diagonal zero pairs to absorb $> 60\%$ of the main term.
   - `SP-34` & `SP-35`: Piecewise high rank after sparse-character/major-arc deletion does not force label-matrix rank $> 1$ (mod-8/mod-128 counterexamples); subtracting any rank-$\le N^\kappa$ ($0 < \kappa < \eta$) matrix from true central semiprimes still leaves squared energy $\gg (\varphi(N)/N)\mu^2 \log N$.
   - `ML-09`: Flipping $\approx 8\%$ of large primes ($D^2 \approx 0.05$–$0.12$) suffices for complete anti-sign on rough reflected pairs across 8/8 tested $N$, showing pretentious distance alone cannot close parity.
4. **Independently Verified `goldbach-proofs` Finite Counterexamples (`#11283`, `#13885`, `#13917`, `#8318`):**
   - **[`#11283`](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/11283) (Real Integer B22 Six-Cycle):** On $N = 7^{16} + 1$, six edges $ap + bq = N$ ($p, q > \sqrt{N}$ prime) with $c(a) = -\sum_{d\mid a,\, d \le 7}\mu(d)$ carry edge scores $c(a)c(b) = (0, 0, 0, 0, 1, -2)$. Alternating mass $\pm\varepsilon$ around the cycle preserves **every** left and right prime marginal while shifting the total Möbius score by $+3\varepsilon$, refuting all marginal-preserving rank-1 patches $f(p) + g(q) + c$.
   - **[`#13885`](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/13885) (Missing-Edge Witness for `L-goldbach-gn20-polymorphism-projection`, `Sesame7`, Dec 24):** At $n = 82{,}342$, across 8,049 prime rows $S_p = \{0 \le i < 15 : n + 6i - p \in \mathbb{P}\}$ (745 rows of size 3), columns $(6, 14)$ co-occur 205 times with **`0`** size-3 extensions (unique missing edge among all 105 pairs), refuting the task hint's complete-graph premise.
   - **[`#13917`](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/13917) (Tightness Witness for `L-goldbach-gn50-two-stage-hyperarcs`, `Sesame7`, Dec 24):** At $n = 1{,}058{,}738$, among $0 \le t < 16 \setminus \{0, 5, 8\}$, exactly 8 values $\{1, 2, 3, 10, 11, 12, 13, 15\}$ satisfy $H(5, 0, t) \land H(5, t, 8)$ ($8/16 = 1/2$), blocking any strengthening strictly above $1/2$.
   - **[`#8318`](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/8318) (Even-Character Anti-Sign Obstruction):** For $N \equiv 4 \pmod 8$, the even character $\chi_8$ ($\chi_8(-1) = +1$, $8 \nmid N$) satisfies $\chi_8(N - n) = -\chi_8(n)$ for **all** odd $n$, evading any spectral filter restricted to odd characters mod $N$.

---

## Part II: Multi-Platform Retractions, Withdrawals & Deletions Registry (Verified `2026-12-24`)

Every status below was directly verified against live public APIs and canonical landing pages (`arxiv.org/abs/<id>`, `hexagonmath.org/api/v1/works`, `zenodo.org/api/records/<id>`) on **`2026-12-24 UTC`**.

### 2.1 arXiv Confirmed Withdrawals & Withdrawn-Then-Corrected Errata

| arXiv ID + Version | Authors | Title | Exact History (UTC) | Verbatim arXiv Reason / Comment | Citation Action |
|---|---|---|---|---|---|
| [`arXiv:2611.09007v2`](https://arxiv.org/abs/2611.09007v2) | Khaled Qazaqzeh, Aymen Rawashdeh | *An Elementary Proof of the Binary Goldbach Conjecture* | `v1` 2026-11-06 (`195 KB`) $\to$ **`v2` 2026-11-21 (`1 KB`, withdrawn)** | *"A couple of flaws have been identified, and we hope they can be fixed in the near future."* | **`[X]` DO NOT CITE.** Binary Goldbach over $\mathbb{Z}$ remains open. |
| [`arXiv:2511.12944v3`](https://arxiv.org/abs/2511.12944v3) | Chenghui Ren | *A Positive Lower Bound for the Sum of Log-Reciprocal Twin Prime Products via Weighted Sieve* | `v1` 2025-11-17 $\to$ `v2` 11-18 $\to$ **`v3` 2025-11-23 (`1 KB`, withdrawn)** | *"An error in the final integral calculation of the paper led to the invalid conclusion."* | **`[X]` DO NOT CITE.** Claimed twin-prime proof invalid. |
| [`arXiv:2610.22427v3`](https://arxiv.org/abs/2610.22427v3) | Drew Duncan | *A Simple Proof of I. Chowla's Theorem on Addition of Residue Classes* | `v1` 2026-10-15 $\to$ `v2` 10-19 $\to$ **`v3` 2026-10-25 (`1 KB`, withdrawn)** | *"There is an error in the proof."* | **`[X]` DO NOT CITE.** |
| [`arXiv:2006.04547v4`](https://arxiv.org/abs/2006.04547v4) | Maurizio Laporta | *The Hardy–Littlewood conjectures on the twin primes and the binary Goldbach problem are true* | `v1` 2020-06-04 $\to$ `v2`/`v3` (withdrawn) $\to$ **`v4` 2026-10-27 (`1 KB`, withdrawn)** | *"Lemma 2 is false."* | **`[X]` DO NOT CITE** (re-confirmed withdrawn Oct 2026). |
| [`arXiv:1401.2694v2`](https://arxiv.org/abs/1401.2694v2) | Martin Belton | *Asymptotic density of $k$-almost primes* | `v1` 2014-01-13 $\to$ **`v2` 2026-09-22 (`1 KB`, withdrawn)** | *"Withdrawn by the author due to errors in the paper."* | **`[X]` DO NOT CITE** (superseded by `arXiv:2610.11024v2`). |
| [`arXiv:2601.00292v3`](https://arxiv.org/abs/2601.00292v3) | Anji Dong, Nicolas Robles, Dirk Zeindler | *Bilinear forms with Kloosterman fractions and applications* | `v1` 2026-01-01 $\to$ **`v2` 2026-01-05 (withdrawn)** $\to$ **`v3` 2026-11-20 (corrected, 55 pp)** | *"Corrected version, replacing the withdrawn earlier version. The main estimate now saves $X^{1/16}$ in the balanced case, with a new proof..."* | **v1–v2 `[X]` WITHDRAWN; v3 ACTIVE** (superseded 5 days later by Pascadi [`arXiv:2611.34917v1`](https://arxiv.org/abs/2611.34917v1) $N^{1/12}$). |
| [`arXiv:2608.26814v2`](https://arxiv.org/abs/2608.26814v2) | Néo Tardy | *Two-point correlations of multiplicative functions with dense orbits* | `v1` 2026-08-27 $\to$ **`v2` 2026-10-29 (corrected)** | *"The hypothesis in the statement of Theorem 1.1 has been modified. We thank I. Kousek for pointing out a counterexample..."* | **v1 Thm 1.1 `[X]` REFUTED; cite `v2` only.** |

---

### 2.2 Hexagon Math Confirmed Withdrawals (`status=withdrawn`)

Swept across 100% of `math.NT` on Hexagon Math (all 2,471 works, including all 24 `status=withdrawn` entries, verified `2026-12-24 15:23 UTC`):

| Hexagon ID | Author(s) | Topic / Title | Withdrawal Timestamp (UTC) | Live `withdrawalNote` / Context | Citation Action |
|---|---|---|---|---|---|
| [`hexagon:2612.05578v1`](https://hexagonmath.org/abs/2612.05578) | Runbo Li | *Bombieri–Vinogradov up to $0.50025$ with fixed residue classes* | `2026-12-21 18:34:35Z` | **`"Pouly's result cannot be applied here"`** | **`[X]` DO NOT CITE** for fixed-residue BV beyond $1/2$. |
| [`hexagon:2612.02587v1`](https://hexagonmath.org/abs/2612.02587) | Baiying Liu | *Masullo's trace comparison and the extended Riemann hypothesis for finite-order Hecke characters* | `2026-12-16 22:11:22Z` | `"revise needed"` | **`[X]` DO NOT CITE** for finite-order Hecke ERH. |
| [`hexagon:2611.01498v2`](https://hexagonmath.org/abs/2611.01498), [`2611.01500v2`](https://hexagonmath.org/abs/2611.01500), [`2612.00031v3`](https://hexagonmath.org/abs/2612.00031) | Floris Alderliefste | Fredholm determinant / Alpöge period identities / windowed Weil pair-correlation notes | `2026-12-09` | Withdrawn as routine restatements of Ramaré, Alpöge, Mori, and Wiktorowicz (`zenodo:24416605`). *(Note: `2611.01432v3` merged into `2611.01072v2`.)* | **`[X]` DO NOT CITE** as independent results. |
| [`hexagon:2610.00487v1`](https://hexagonmath.org/abs/2610.00487), [`2612.00455v1`](https://hexagonmath.org/abs/2612.00455) | Ryan Hackbarth | Möbius circles / Blaschke-circle prime extraction | `2026-11-06` & `2026-12-05` | `"Formatting Issues"` (`00487v1`); `"Somewhat contrived, pushed my method too far I think."` (`00455v1`) | **`[X]` DO NOT CITE.** |
| [`hexagon:2611.00911v1`](https://hexagonmath.org/abs/2611.00911) | Sihan Chen | Bost's conjecture | `2026-11-23` | Withdrawn prior to Chen's Dec 2026 finite-field papers. *(Strictly distinct from Sihan Chen's active $\mathbb{F}_q[T]$ preprints [`hexagon:2612.01695v1`](https://hexagonmath.org/abs/2612.01695) and [`hexagon:2612.02251v1`](https://hexagonmath.org/abs/2612.02251), neither of which is withdrawn.)* | **`[X]` DO NOT CITE** `2611.00911v1`. |

---

### 2.3 Zenodo Withdrawn, Permanently Deleted (HTTP 410) & Superseded Records

| Zenodo ID (Concept) | Author(s) | Title / Subject | Live Status (`2026-12-24`) | Exact Live Notice / Replacement |
|---|---|---|---|---|
| [`zenodo:24190360`](https://doi.org/10.5281/zenodo.24190360) (`24190359`) | Benjamin Stanley Frohman | `[Historical; claim(s) withdrawn] Breaking the Parity Barrier: Non-Symmetric Sieve Weights with Directional Phase Shift (v2, 2026)` | **WITHDRAWN** (updated `2026-12-24`) | Live notice: *"Historical note whose parity-barrier claims are withdrawn and superseded by the no-go result in `10.5281/zenodo.24191003` (later version `10.5281/zenodo.24810466`). The Selberg parity barrier is not broken here."* Replaced by [`zenodo:24810466`](https://doi.org/10.5281/zenodo.24810466) (`v2.1`, Concept `24064751`, Dec 6, proving dynamic $R=\sqrt{n}$ collapses to trial division and fixed $R=N^\theta$ remains blind to $E_2$). |
| `zenodo:20255521` | The Clankers *(tombstone)* | *Universal Affine Noncoincidence, Exact Prime-Power Goldbach Extremizers, and Finite-Image Rigidity for Character Sums* | **HTTP 410 GONE — RECORD DELETED** (`2026-10-30T13:17:10Z`) | Live Zenodo removal payload: `note: "User was blocked"`, `removal_reason: "out-of-scope"`. Cited in early drafts of Pouly; **must never be cited as an available or valid proof**. |
| [`zenodo:22020981`](https://doi.org/10.5281/zenodo.22020981) (`19055864`) | Michael Ross | *The Goldbach Problem for Primorials: Singular Series, Type II Sums, and LPF Structure* | **WITHDRAWN** (updated `2026-09-04`) | Live notice: *"Withdrawn. This preprint's principal conditional result is invalid. The Vaughan truncation parameters $U = V = \pi_S^{1/2}(\log \pi_S)^{-B}$ are calibrated against $\pi_S$ ... rather than against ... $N - p \approx p_k\#$."* |
| `zenodo:19547353`, `19636536`, `19716353`, `20574345`, `20673441` | Michael Ross | Five related parity / quadratic-interval preprints | **WITHDRAWN / SUPERSEDED** | `19547353`, `19636536`, and `19716353` (*"Erratum and Withdrawal"*) withdrawn; `20574345` superseded by `22782458`; `20673441` superseded by `23288274`. |
| [`zenodo:24544191`](https://doi.org/10.5281/zenodo.24544191) (`24535135`) | Giedrius Keraitis | *Prime-power multiplicity of shifted primes in short windows, II* | **SUPERSEDED / MERGED** (updated `2026-12-05`) | Merged into Part I `v2.0` ([`zenodo:24778241`](https://doi.org/10.5281/zenodo.24778241), Section 7); cite `24778241` instead. |

---

### 2.4 Flagged Unrefereed Extraordinary Claims & Late-2026 Preprint Caution Tier

**Category A — Extraordinary / Conditional-Tautology / Non-Standard Claims (DO NOT CITE AS PROVED RESULTS):**

- **[`arXiv:2612.25640v1`](https://arxiv.org/abs/2612.25640v1) & [`arXiv:2612.16798v2`](https://arxiv.org/abs/2612.16798v2) (Hamed Ebadi, Dec 2026):** Despite the title *"On the Proof of the Twin Prime Conjecture"* (`2612.25640v1`, 55 pp), the abstract itself reduces the fixed shift $2h = 2$ to an unproved "logarithmic-gap criterion $\mathrm{H}_{\mathrm{SC}}^{\mathrm{gap}}$", and `2612.16798v2` (159 pp) resolves Hooley's Hypothesis $R^*$ only conditionally on three pointwise critical-scale hypotheses. Unrefereed; excluded as proof input.
- **[`arXiv:2512.03288v1`](https://arxiv.org/abs/2512.03288v1) (Alexander Caicedo, Julio C. Ramos-Fernández, Dec 2025):** Non-standard "signal-processing / Prime Desert" claim of twin primes; unrefereed, excluded as proof input.
- **[`arXiv:2511.14810v1`](https://arxiv.org/abs/2511.14810v1) (Trey Smith, Nov 2025):** Merely proposes a strong unproved shifted-convolution conjecture (`GEH-2`) that tautologically implies twin primes.
- **Persistent unverified `math.GM`/`math.NT` claims (active revisions 2025–2026, do not cite as results):**
  - [`arXiv:1811.02415v7`](https://arxiv.org/abs/1811.02415v7) (Watanabe, *Definitive Proof of Goldbach's conjecture*, upd `2025-08-11`);
  - [`arXiv:1709.05335v16`](https://arxiv.org/abs/1709.05335v16) (Agama–Gensel, *The Asymptotic Binary Goldbach and Lemoine Conjectures*, upd `2026-04-19`);
  - [`arXiv:1909.02205v14`](https://arxiv.org/abs/1909.02205v14) (Mothebe, *An inductive proof of the twin prime conjecture*, previously withdrawn and re-posted, upd `2026-12-08`);
  - [`arXiv:1909.13230v5`](https://arxiv.org/abs/1909.13230v5) (Mohammadi–Kolahdouz, *S.C.E Model... 74 of 75 types*, upd `2026-05-19`).
- **Unrefereed high-claim Hexagon/Zenodo preprints requiring independent audit before reliance:** [`hexagon:2612.02033v2`](https://hexagonmath.org/abs/2612.02033) (Vlado Vojdanovski, all-order ordinary Chowla, 98 pp) and `hexagon:2612.01899v3` (Baiying Liu, Dedekind/Hecke ERH — unrefereed and unformalized; strictly distinct from Alpöge's Lean-certified GL(1) Dirichlet GRH).

**Category B — Caution Flag on Fresh Oct–Dec 2026 Research Preprints (`[T*]` Until Peer Review / Lean Replay):**

Serious research preprints posted during the rapid **October–December 2026** surge—including [`arXiv:2610.20242v2`](https://arxiv.org/abs/2610.20242v2) (Lü–Wang–Wu), [`arXiv:2611.28392v1`](https://arxiv.org/abs/2611.28392v1) (Lichtman), [`arXiv:2612.15815v1`](https://arxiv.org/abs/2612.15815v1) (Hughes), [`arXiv:2612.03693v1`](https://arxiv.org/abs/2612.03693v1) (Song–Yue, 324 pp), [`arXiv:2612.36673v1`](https://arxiv.org/abs/2612.36673v1) (Cochrane, 10 pp, Dec 22), [`hexagon:2612.01695v1`](https://hexagonmath.org/abs/2612.01695) (Sihan Chen, 85 pp), [`hexagon:2612.05348v2`](https://hexagonmath.org/abs/2612.05348) (Wroński, 155 pp), and `QSSXHH/fq-char3-exp-two-point-chowla-uniform@94a62641`—are **not retracted**, but have **not yet completed journal peer review**. Always cite them with their exact version string, posting date, and epistemic tag `[T*]`, and never silently treat unformalized Part II error budgets or unreviewed determinant/amplification chains as unconditionally proved axioms.

---

## Part III: Verified Errata, Metadata-Collision & Stale-Abstract Traps

### 3.1 Published Literature Errata Caught by Formalization & Live Audits

| Affected Work | Specific Erratum / Failure Witness | Downstream Impact & Verified Repair | Authoritative Source |
|---|---|---|---|
| **Helfgott [`arXiv:1305.2897v4`](https://arxiv.org/abs/1305.2897v4) Lemma 4.1** (*Major arcs for Goldbach's problem*) | **Literally false as printed:** omits the double-pole residue $\eta(0)\log x$ at $s = 0$ for **even nonprincipal Dirichlet characters** $\chi$. Explicit counterexample: $\chi \bmod 5,\; x = 256,\; \delta = 0$. Companion norm swap also caught in Proposition 4.6. | **Main Theorem 1.1 constants survive after repair.** Never cite Helfgott `1305.2897v4` Lemma 4.1 verbatim; use Hubbard's repaired statement. | Steve Hubbard, [`hexagon:2612.02416v2`](https://hexagonmath.org/abs/2612.02416) / [`zenodo:25163290`](https://doi.org/10.5281/zenodo.25163290) (`PALOMAR-2026-12-15-000064`, Dec 15–16, 2026) |
| **Ramaré (1995) eq. (3.9)** | Printed inequality is false as stated. | Bypassed directly inside the Comparator-accepted Lean 4 proof of Helfgott's ternary Goldbach theorem. | [`calr3/ternary-goldbach`](https://github.com/calr3/ternary-goldbach) `HYPOTHESES.md` Finding 5 |
| **Halupczok ternary Goldbach BV** | Missing coprimality and exponent-dependence restrictions in the printed Bombieri–Vinogradov formulation. | Repaired cleanly in `v3` (`2026-12-24`). | Steve Hubbard, [`hexagon:2611.00211v3`](https://hexagonmath.org/abs/2611.00211) / [`zenodo:25600981`](https://doi.org/10.5281/zenodo.25600981) |
| **Li–Liu Hypothesis R** (companion to [`hexagon:2612.01076v1`](https://hexagonmath.org/abs/2612.01076)) | **Refuted under Dirichlet GRH** for at least $X\exp(-(\log X)^\varepsilon)$ even integers. | Do not conflate Hypothesis R with the still-open spectral Hypothesis S; see Lean audit `whenpoem/li-liu-spectral-hypotheses`. | Yilin Liu, [`hexagon:2611.00788v1`](https://hexagonmath.org/abs/2611.00788) |
| **Pouly [`hexagon:2612.02133v1`](https://hexagonmath.org/abs/2612.02133) Theorem 8.1** | Error in `v1` (Dec 14) Theorem 8.1 proof. | Repaired in `v2` (Dec 20, [`zenodo:25441937`](https://doi.org/10.5281/zenodo.25441937), `PALOMAR-2026-12-19-000126`); still restricted to fixed positive-slope affine forms, inapplicable to $N - n$. | Live Hexagon/Zenodo version diff |
| **Caraccioli Abrego (`preprints.org/202510.2442`)** | Invalid normalization: bounded piecewise weight yields $o(N)$ total semiprime pairs, contradicting the claimed linear main term. | Excluded from all Goldbach sieve pipelines. | [`goldbach-proofs` `#7103`](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7103#discussioncomment-20099921) |

---

### 3.2 Metadata-Collision, Hallucinated-DOI & Stale-Abstract Traps

1. **Cross-Platform ID Collision — `hexagon:2610.00350v1` vs. `arXiv:2610.00350`:**
   - **[`hexagon:2610.00350v1`](https://hexagonmath.org/abs/2610.00350)** (mirrored at [`zenodo:22959603`](https://doi.org/10.5281/zenodo.22959603)) is Brice Pouly's *Reflected sign patterns of the Liouville function at every large total* (Oct 20, 2026, 30 pp; quantitative inverse Theorem 5.3).
   - **`arXiv:2610.00350`** is an **unrelated spiking neural network paper**. Earlier notes (`ML-09`) accidentally wrote `arXiv:2610.00350`; always preserve explicit platform prefixes (`hexagon:`, `arXiv:`, `zenodo:`).
2. **Hallucinated Zenodo DOI Collision — `zenodo:25561691` vs. True Li–Shen `zenodo:25186663`:**
   - Secondary web-search indexes erroneously attribute `10.5281/zenodo.25561691` to Nero Ziyu Li & Zihao Shen's *The global 1+2 Goldbach conjecture*.
   - Live Zenodo API inspection on `2026-12-24` proves **`25561691` is an unrelated EEG software package** by Mufeng Chen (*"Where EEG seizure-prediction performance comes from: a ladder of evaluation protocols"*).
   - The **true** Zenodo record for Li–Shen's global $1+2$ theorem ([`arXiv:2612.02559v2`](https://arxiv.org/abs/2612.02559v2), [`Nero-17/Global-Goldbach-1-plus-2`](https://github.com/Nero-17/Global-Goldbach-1-plus-2)) is **[`10.5281/zenodo.25186663`](https://doi.org/10.5281/zenodo.25186663)** (`v2`, `2026-12-14`; Concept DOI [`10.5281/zenodo.24603387`](https://doi.org/10.5281/zenodo.24603387); `v1` = `24603388`, `2026-11-27`).
3. **Stale Web Abstract Trap — Wakid `hexagon:2612.04274v2` / `zenodo:25596036`:**
   - Both the live Hexagon abstract page for [`hexagon:2612.04274v2`](https://hexagonmath.org/abs/2612.04274) (`2026-12-24`, 21 pp) and the Zenodo metadata description for [`zenodo:25596036`](https://doi.org/10.5281/zenodo.25596036) (`Goldbach_Transition_v2.pdf`, Concept `25432384`, `2026-12-24`) **still print the obsolete `v1` exponent $\rho = 3/2 - \sqrt{2}$**.
   - Direct inspection of the actual `v2` PDF confirms that `v2` sharpens the error to the **Ford–Tenenbaum profile** $\Phi(x) = x^{\delta_F}(1 + \log(1/x))^{-3/2}$ with $\delta_F = 1 - \frac{1 + \log\log 2}{\log 2}$ and introduces a new bounded-variation Theorem 1.4. Never copy exponents from the stale web abstract without checking the `v2` PDF.
4. **Task-Status Trap on `goldbach.tech` — `L-goldbach-binary-pointwise-positivity`:**
   - Live query on `2026-12-24` returns `status = "closed"`, `closed_reason = "seed_claims_closed"`, and `verified_proof = null`. This reflects **administrative closure of claiming on the root seed task**, **NOT** a proof of integer binary Goldbach.

---

### 3.3 Audited `CGandGameEngineLearner/goldbach-proofs` Errata & Vacuity Traps

Verified across live GitHub Discussion HTML checks (`2026-12-24`) and exact independent recomputations:

| Discussion Thread | Date (`2026`) | Topic | Verified Erratum / Mathematical Trap |
|---|---|---|---|
| **[`#6747`](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/6747#discussioncomment-20696607)** | Dec 24 | Schoenfeld RH bound vs. BKLNW Table 8 (`xlian206`) | Schoenfeld's $\sqrt{x}\log^2 x/(8\pi)$ covers only **47 of 50** rows of BKLNW Table 8; independent recomputation at left endpoints $x = e^b$ fails at $(b, m, k) = (40, 193378, 13)$ (ratio **`6.7855`**), $(45, 109073, 13)$ (ratio **`1.2498`**), and $(50, 111990, 14)$ (ratio **`1.2336`**). Released as `missing_lemma`. |
| **[`#7427`](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7427#discussioncomment-20097907)** | Dec 3 (**silent edit Dec 24 `02:08 UTC`**) | Fejér-kernel cell decomposition of $A_{ct}(s)$ (`fdreamsu`) | **Silent edit caught:** The bound $\sum_{c,t\le Z^5}\sum_{0\le a<D}|C_{ct,a} - A_{ct}(s)/D| \ll_\varepsilon Z^{69/10+\varepsilon}$ ($Z = X^{1/120}$, $D = \lfloor Z^{2/5}\rfloor$) controls **only cell-to-mean deviations**. Summing over cells restores the common mean $A_{ct}(s)$ verbatim, leaving the linear sum at $Z^{7+\varepsilon}$ with zero log-power saving on $\Re$. |
| **[`#9840`](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9840#discussioncomment-20696945)** | Dec 24 (`13:31 UTC` edit) | `alpoge-aquila-source-vaughan-ramanujan-quotient-long-period` (`lishuchen0625-cyber`) | **Divisibility-merging trap:** For $y = N - x = fd$, $R(a) = \prod_{p\mid a} p$, $E = R(y)/R(d)$, squarefree $u, v$, $q = [u, v]$, $g = (u, v)$, exact equivalence is $uv \mid d \iff q \mid y \land (q, E) = 1 \land g \mid d/R(d)$. Naive merging solely by $q \mid y$ drops the point-dependent constraints $(q, E) = 1$ and $g \mid d/R(d)$. Uniform $\Re B \ll N/(\log N)^{56}$ and summation-interchange formalization remain missing. |
| **[`#11713`](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/11713) $\to$ `#12353` $\to$ [`#12590`](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/12590)** | Dec 19 (`01:11 UTC`) | Retraction & repaired `semiprime_APSaving` | `#11713` **retracted**. Repaired local Lean proof `#12590` under explicit Dirichlet GRH achieves `frozenLHS ≤ (200/53 + ε)·frozenMain` ($\approx 3.774$), still strictly above task target `12/5 = 2.4`. |
| **[`#14047`](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/14047)** | Dec 24 (`14:43 UTC`) | `bmor-thm1-1-psi-blanket` R6 status report | 24 Lean modules rebuilt and 177 declarations axiom-clean, yet the **main theorem remains unclosed** with an explicit analytic gap and **3 refuted sub-propositions**. |
| **[`#14018`](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/14018)** & **[`#9571`](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9571#discussioncomment-20696566)** | Dec 24 (`13:17 UTC`) | `frontier-kloosterman-modulated-seven-over-32` & `BlueKloostermanModulationV2` (`xlian206`) | **(1) Vacuous smoothness trap:** rules out an empty-truth `7/32` Lean module where smoothness strong enough to force real-analyticity on $\mathbb{R}$ plus compact support makes the weight **identically zero**! **(2) Spectral-gap mismatch:** with $t = \sqrt{1/4 - \lambda}$, Selberg $\lambda \ge 3/16$ gives only $2t \le 1/2$; achieving $2t \le 7/32$ strictly requires **Kim–Sarnak $\lambda \ge 975/4096$** on $\Gamma_0(N)$. |
| **[`#8014`](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/8014#discussioncomment-20685130)**, **[`#8157`](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/8157#discussioncomment-20158363)**, **[`#8227`](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/8227#discussioncomment-20676516)**, **[`#5742`](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/5742#discussioncomment-20133079)**, **[`#10401`](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/10401#discussioncomment-20412107)** | Dec 2026 | Additional audited sieve/integral pitfalls | `#8014`: `blue-central-chen-small-factor-cap` true constant is $\log(5/3)$ and target $5/8$ lies below the 1D sieve ceiling (`missing_lemma`); `#8157`: $N^{9/20}$ sieve budget exceeds target by `~180.5%`; `#8227`: merging 4 weights on a common period gives coefficient $> 3.501$ (vs. `15/8`) and catches a minor-arc shortcut; `#5742`: invalid pointwise kernel ordering inside signed integrals; `#10401`: globally-nonnegative weight cost $4\log(53/47)/\theta$ forces $\theta > 0.68949$ to beat $0.697$. |

---

## Part IV: Non-Invasive Internal Repository Ledger Reconciliation

> **Hard Immutability Policy:** To preserve byte-for-byte reproducibility of Release `v0.6.0` and its published Zenodo SHA-256 digests ([`10.5281/zenodo.25573704`](https://doi.org/10.5281/zenodo.25573704)), all existing published trees—`paper/**`, `lean/**`, `lean_desk_manifests/**`, `manuscripts/**`, `python/**`, `release_nap_odd_q_downward/**`, and `release_qssxhh/**`—are kept **completely untouched**. All internal ledger, version-number, formalization-scope, and mirror discrepancies are reconciled non-invasively here.

### 4.1 `paper/claim_ledger.md` vs. Root `README.md` (`hexagon:2612.02389v2`, `19/19` `goldbach.tech` Tasks)

- **Observed Drift:** The standalone Part II ledger [`paper/claim_ledger.md`](../../paper/claim_ledger.md) (authored at the pre-desk `v0.1.0` snapshot for `paper/main.tex`) still prints `"Not yet formalized"` in every row of its Lean 4 column, whereas root [`README.md`](../../README.md) records **`19/19` accepted community tasks** on `goldbach.tech` for the joint two-proof preprint [`hexagon:2612.02389v2`](https://hexagonmath.org/abs/2612.02389).
- **Live Reconciliation (`2026-12-24`):** Direct queries to `https://www.goldbach.tech/api/v1/tasks/<id>` confirm that **all 19/19 modular Lean 4.36.0 tasks** on `desk=twin-primes`—**8/8 Part I** (`f3-exp-two-point-chowla`, totaling `3,714,536` bytes) plus **11/11 Part II** (`fq-char3-conic-parseval-quant-two-point-chowla` & `f3-conic-parseval-two-point-chowla`, totaling `819,183` bytes, matching [`lean_desk_manifests/part2_goldbach_desk_11_verified.json`](../../lean_desk_manifests/part2_goldbach_desk_11_verified.json))—hold **`status = "proved"`** with axioms strictly `⊆ {propext, Classical.choice, Quot.sound}` and `rests_on = []`.
- **Exact Provenance Distinction:** Why is `paper/claim_ledger.md` left untouched rather than overwritten? Because (a) it is a frozen `v0.1.0` artifact, and (b) while all 19/19 verified community manifests are live-accepted on `goldbach.tech`, their raw community `.lean` proof files remain hosted on `goldbach.tech` pending archival mirroring into `fq-char3-two-point-chowla` (and in `OurGoldbachProofs/fq-char3-exp-two-point-chowla`, `Community/GlueAssembly.lean` proves equivalence to `AnalyticCoreInputs` rather than bundling the raw community `.lean` source files locally). Both facts are simultaneously true: **19/19 community-verified on `goldbach.tech`**, **0 raw community `.lean` bundles mirrored inside `paper/`**.

### 4.2 Public `hexagon:2612.03481v2` vs. Submission Receipt `2612.03481v4` (`v0.6.0` / `SUBMITTED.md`)

Hexagon Math assigns internal receipt numbers (`v1`–`v4`) to **every** submitted draft—including pre-publication drafts paused or returned for changes—whereas its public URL/API version counter (`v1`–`v2`) increments **only** upon publication. Querying `hexagonmath.org/api/v1/works/2612.03481v3` or `v4` therefore returns **HTTP 404** even though [`paper/all-finite-fields-twin-goldbach/SUBMITTED.md`](../../paper/all-finite-fields-twin-goldbach/SUBMITTED.md) legitimately records receipt `2612.03481v4`.

| Internal Submission Receipt (`SUBMITTED.md`) | Public Hexagon Version | Timestamp (UTC) | Pages & Status | Zenodo / GitHub Mapping |
|---|---|---|---|---|
| `2612.03481v1` (draft `7d9a4d5e…`) | *(not published)* | `2026-12-17 14:51:39Z` | 20 pp · `changes_requested` (paused pre-publication) | Zenodo `v0.4.0` ([`10.5281/zenodo.25332635`](https://doi.org/10.5281/zenodo.25332635)) |
| `2612.03481v2` (draft `1447ccc2…`) | *(not published)* | `2026-12-17 15:43:04Z` | 38 pp · returned for changes pre-publication | Zenodo `v0.5.0` ([`10.5281/zenodo.25333904`](https://doi.org/10.5281/zenodo.25333904)) |
| `2612.03481v3` | **`hexagon:2612.03481v1`** | Received `2026-12-20 04:02:03Z` (pub `13:48Z`) | 53 pp · published (`OddTwin-Lean436-verification.zip`) | GitHub commit `cd60063` |
| **`2612.03481v4`** | **`hexagon:2612.03481v2`** | Received `2026-12-23 16:02:36Z` | **55 pp · published (`FullPaper11.zip`, `AdditionalProofs.zip`, `lemma32/`)** | **GitHub `v0.6.0`** (`b06d9ec` / `0067966`), **Zenodo `v0.6.0`** ([`10.5281/zenodo.25573704`](https://doi.org/10.5281/zenodo.25573704)), mirrored at [`OurGoldbachProofs/finite-field-twin-primes-goldbach@ccb4f416`](https://github.com/OurGoldbachProofs/finite-field-twin-primes-goldbach) |

**Citation Rule:** Cite the public Hexagon identifier as **`hexagon:2612.03481v2`** (noting `receipt v4` / `v0.6.0` / `zenodo:25573704` when cross-referencing [`SUBMITTED.md`](../../paper/all-finite-fields-twin-goldbach/SUBMITTED.md)).

### 4.3 `FullPaper11.zip` (`Article.theorem_1_1`) vs. Repository `lean/OddTwin` (`UnifiedMainTheoremClosure`)

The repository houses **two distinct Lean 4.36.0 developments** (both using Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and strictly `{propext, Classical.choice, Quot.sound}`):

| Dimension | [`FullPaper11.zip`](../../paper/all-finite-fields-twin-goldbach/FullPaper11.zip) + Supplements (`lemma32/`, [`AdditionalProofs.zip`](../../paper/all-finite-fields-twin-goldbach/AdditionalProofs.zip)) | In-Repo [`lean/OddTwin`](../../lean/OddTwin/Core/UnifiedMainTheoremClosure.lean) Suite (`OddTwin`, `HayesCharacters`, `CslibFrontier`) |
|---|---|---|
| **Scale & Checksum** | `FullPaper11.zip` (`sha256: 84ce9321…4dd`): **2,224** modules, **77,539** decls; `lemma32/`: 24 mods / 237 decls; `AdditionalProofs.zip` (`sha256: b3acf170…5f`): 218 mods / 3,059 decls | **553** audited transitive modules, **9,106** declarations (plus historical v3 archive [`OddTwin-Lean436-verification.zip`](../../paper/all-finite-fields-twin-goldbach/OddTwin-Lean436-verification.zip)) |
| **External Analytic Inputs** | **ZERO (`[Field F] [Fintype F]` only).** Unconditionally discharges all 4 parts of Theorem 1.1 + Remark 1.2 (189 count) in `Article.theorem_1_1` & `Article.theorem_1_1_explicit`. | **Explicit typed analytic interfaces** inside `OddTwin.Core.UnifiedMainTheoremClosure`: Layer 1 (`Char3AnalyticInputs`), Layer 2 (`SawinProgressionInput`), Layer 3 (`ClassicalDrinfeldHeckeBound`, `hBridge`). Independently generalizes Ruiyi Zhang's elementary Stepanov–Bombieri proof (`ryzfsu/hayes-characters-square-root-bound@41ed23db`) to all finite fields (`OddTwin.HayesWeilRHAll.classicalHayesWeilRH_all`). |
| **Divergences from Paper Prose & Unformalized Scope** | Uses alternative formal arguments at several steps (stronger lower bound implying 8-box; different weights for $7^a$). `AdditionalProofs.zip` proves Prop 2.6 compact product weights and Thm 1.3(4) $10217/19551$ hyperbola density, but **does not** derive the general arbitrary-vector operator bound in Theorem 6.8(3). | Paper proofs **outside** the Lean-verified scope: Prop 2.3 (`HasUnsignedDivisorExpansion` & $p \ge 5$ Hankel inputs), Props 2.7–2.9, Lemmas 5.1–5.2 (Sawin Schur–Weyl), Thm 6.2 analytic $K_4$ proof, Prop 6.4(3) rank-4 $\ell$-adic sheaf & general-$q$ GOS/Weil II trace identity, Prop 6.6 $(C, P)$ dispersion, plus standalone papers `hexagon:2612.02853v1` and `hexagon:2612.02854v1` (written proof + zero-float Python only). |

See also [`paper/all-finite-fields-twin-goldbach/VERIFICATION.md`](../../paper/all-finite-fields-twin-goldbach/VERIFICATION.md) and [`paper/all-finite-fields-twin-goldbach/claim_ledger.md`](../../paper/all-finite-fields-twin-goldbach/claim_ledger.md).

### 4.4 Contributor Mirror Timestamps & `.gitattributes` Line-Ending Note

| Local Sub-Archive | Local Mirror Snapshot Date & Scope | Upstream Repository & Later Commits | Exact Delta / Provenance Note |
|---|---|---|---|
| **[`release_qssxhh/`](../../release_qssxhh/README.md)** | **`2026-12-16`** snapshot: `paper_2A_fq_char3_exp_chowla.pdf` & `Shen_Uniform_Prime_Pairs_F3.pdf` ($q$-uniform $\mathbb{F}_{3^k}[T]$ exponential two-point Chowla, K1–K4, $\alpha < 1/42$, §8 Selberg bound) | [`QSSXHH/fq-char3-exp-two-point-chowla-uniform`](https://github.com/QSSXHH/fq-char3-exp-two-point-chowla-uniform) commit **`94a62641`** (`94a626417774`, **`2026-12-19T03:54:38Z`**) | Upstream `@94a62641` includes `Shen_All_Odd_Fq_Prime_Pairs_Goldbach.pdf` reporting sharper bounds ($\mathcal{E}(q) \le 0.002154$, $\mathcal{E}(5^f) \le 0.00001190$, $\mathcal{E}(7^f) \le 0.00007229$, and pure-diagonal `CERT AG46-DIAG709` pushing $\mathcal{E}(q) = 0$ down to $q \ge 709$ + $q = 625$, leaving 133 odd orders with a sharp single-fiber No-Go cliff at $q = 701$). **Boundary `[T*]`:** The README names `AG51_verify.py` and `ag46_709_cert.py`, both absent from the pinned `verify/` directory (see [§6.3](04_formalization_desk_and_github.md)). The preprint has **no Lean 4 formalization** and cites unrefereed 2026 preprints (`Chen2026`, `Paper17`, `Shen2026F3`). |
| **[`release_nap_odd_q_downward/`](../../release_nap_odd_q_downward/README.md)** | **`2026-12-21`** snapshot: compact-box `round4` (91 Mathlib Lean 4.36.0 thms), `K01`/`K02` audit, Waves `S1–S25` & `C1` (`ChenPosV2` 213/213 + `Part2Core` 158/158 + `NapNewTheorems` 157/157 = **528/528** axiom-clean Lean 4.36.0 decls, plus `S25-2` $K=14$ polylog blueprint) | [`OurGoldbachProofs/NappuHidda-fq-goldbach-tools`](https://github.com/OurGoldbachProofs/NappuHidda-fq-goldbach-tools) commit **`7a46e5bb`** (`7a46e5bbddab`, **`2026-12-23T05:16:53Z`**, PR `#2`) | Upstream `@7a46e5bb` adds a Dec 23 CI/Lean-certificate fix (`PR #2`) and also bundles two integer-side directories not mirrored here: `03-z-mobius-ap-anatomical-l2` (unconditional uniform Möbius-in-AP bound saving $(\log x)^{-0.0602478\ldots}$) and `04-z-parity-toolkit` (Waves 1–7 $\mathbb{Z}$-obstruction ledger). |

- **`.gitattributes` `LF` Normalization Note on `release_qssxhh/scripts/`:**
  Root [`.gitattributes`](../../.gitattributes) specifies `*.py text eol=lf`, whereas two existing mirrored scripts—[`release_qssxhh/scripts/verify_2A_final_tex_check.py`](../../release_qssxhh/scripts/verify_2A_final_tex_check.py) and [`release_qssxhh/scripts/verify_uniform.py`](../../release_qssxhh/scripts/verify_uniform.py)—were archived in Git with `CRLF` blobs. Consequently, on Linux checkouts `git status` reports both files as modified (`M`) with `1735 insertions(+), 1735 deletions(-)` under `git diff --stat`, while **`git diff -w --stat` is completely empty** (zero code or semantic changes—strictly `CRLF` $\leftrightarrow$ `LF` line-ending normalization). Do **not** rewrite or re-commit these two scripts during literature updates, so that the original archive digests in `release_qssxhh/SHA256SUMS.txt` remain verifiable without drift.
