# Wave S15-2: Dec 17–20, 2026 Fresh Mechanisms Creative Transfer Test

> **Author:** `nap`  
> **Date:** 2026-12-20  
> **Overall Wave Verdict:** **`ALIVE_TOOL`** (0/4 sparks break the `q = 5, 7` / `134/134` open odd fields `< 719` or integer `Z` binary Goldbach `1+1` ceiling; 4/4 yield verified tools, exact diagnostics, or clean auxiliary-problem transfers.)  
> **Epistemic Status:** `恒等变换 / 新归约 / 条件性突破（辅助工具层）` — no unconditional breakthrough on the target parity barriers.  
> **2026 Literature Baseline:** Classic RH and Dirichlet GRH are proved (Alpöge, Nov 2026; Lean FRO verified; journal peer review pending). All `arXiv:` and `hexagon:` identifiers are strictly separated below. All primary sources were fetched and inspected verbatim via Gate-0 live HTTP LaTeX source downloads.

---

## Executive Verdict Matrix

| Spark | Primary Source (Strict ID) | Provenance & Lean | Verdict | End-State Ceiling (`q=5,7` / `134/134` / `Z 1+1`) | Epistemic Class |
|---|---|---|---|---|---|
| **E1** | `arXiv:2612.04734` v2 (Bag–Baier–Chakraborty–Lynch, Dec 17, 2026) | 4 human authors + AI-assisted drafting disclosed; no Lean | **`ALIVE_TOOL`** | **NO** — unlocks `X^2` (`V1` mod `E^2`) and `X^{p-1}` (`D_* = D R^{p-1}`), fails on `X^2+h` and `X^p` (`Q^p\|K`, exact loss `Q^{1-1/p}`). Does **not** break `DE-FQ-104` codim-1 mult-1 lock or `DE-FQ-102` Branch I wall. | 新归约 / 工具（无条件函数域大筛准则） |
| **E2** | `hexagon:2612.04483v1` (Everglaise, Dec 19, 2026) | Primarily AI-generated, "Human understanding: no parts", unrefereed, no Lean | **`DEAD_ON_ARRIVAL`** *(for `T_5^{surv}` / parity)* / **`ALIVE_TOOL`** *(for `F_q[T]` inverse LS)* | **NO** — engine migrates to `F_q[T]` inverse large sieve (Green Problem 47), but `|A mod pi| <= (|pi|+1)/2` fails completely on `lambda=+1`, twin primes, linear/Cartier slices, and `T_5^{surv}` polytope. | 迁移工具（条件性/未评审；目标天花板锁死） |
| **E3** | `hexagon:2612.04812v1` (Pouly, Dec 20, 2026) + `arXiv:2612.29402` v1 (Richter–Teräväinen, Dec 17, 2026) | Pouly: LLM-assisted, unrefereed, no Lean. R–T: human authors (EPFL/Cambridge), minimal AI suggestion, no Lean | **`DEAD_ON_ARRIVAL`** *(for parity breaking / `1+1`)* / **`ALIVE_TOOL`** *(for aux `F_q[T]` quadratic `lambda` & shifted-prime GPs)* | **NO** — Pouly gives only `eta > 0` lower density and requires complete multiplicativity (`P(y)=y(y+1)=D_i r_i` forces compositeness when `deg D_i != deg r_i`). R–T multi-box `[K]^ell` suppresses diagonals as `K^{-ell}`, but GPY `Lambda^{GY}_R` is parity-blind. | 恒等变换 + 新归约（辅助问题） |
| **E4** | `hexagon:2612.04011v1` Appendix D (+ E) (Wroński, Dec 18, 2026) | 100% AI-generated math/text, unrefereed; Lean 4.33.1 checks only downstream transfer, **not** App. D/E | **`ALIVE_TOOL`** | **NO** — **no fatal gap found** in Appendix D (`eq. (K)` is GRH-free, Ramanujan-free, Droll `(1.1)`-free). Transfers cleanly (even stronger, `theta=0`, no `C^6` loss) to `F_q[T]` via `KUZ-Th(Q_0)` for exceptional sets `E_q(n)`, but `lambda_0=(25/57)a -> 0` as `a -> 0`, giving zero power saving for `Z 1+1`, `q=5,7`, or `5/8` (`DE-Z-69`). | 条件性突破（仅限正指数例外集工具；单 `N` 锁死） |

---

## Detailed Analysis & Verification

*(Tags: `[T]` verified theorem / exact identity from verbatim source + algebraic check; `[T*]` conditional/unrefereed claim; `[N]` pure-stdlib Python check in `scripts/exp_s15_2_dec2026_sparks.py` via `py -3 -B -I`, exit `0`; `[X]` barrier / no-go.)*

### Spark E1 — `arXiv:2612.04734` v2 (Bag–Baier–Chakraborty–Lynch, Dec 17, 2026)

**Verbatim Theorems `[T]`:**
- **Theorem 1 (`main:criterion`):** For $F \in \mathbb{F}_q[t][X]$ of degree $k \ge 2$ in $X$ (characteristic $p$), $D_F(Q_0, N_0) \ll_{\varepsilon, F, q} Q^\varepsilon(Q^{k+1}+N)$ holds for all $\varepsilon > 0$ iff $M_F(\kappa) = q^{o(\kappa)}$ iff $F$ is **exceptional**: $p \nmid k$ and $F' \mid F$ in $\mathbb{F}_q(t)[X]$ (equivalently $F = (X - \xi)^r F_0(X^p)$ with $1 \le r < p$, $r \equiv k \pmod p$).
- **Theorem 2 (`main:size`):** Every nonexceptional $F$ forces $M_F(\kappa) \ge q^{\kappa/3 - C}$ (loss $\ge c Q^{1/3}$ at the critical scale $N = Q^{k+1}$). Specifically: (a) if $p \nmid k$ and $F' \nmid F$, $\beta_p = \max(1/3, (p-1)/(2p))$ gives $Q^{\beta_p}$ loss; (c) if $p \mid k$ with $u = p^e \parallel k$, Frobenius gives $M_F(\kappa) \ge q^{\lceil (1-1/u)\kappa \rceil}$.
- **Theorem 3 (`main:bezout`):** Uniform-in-$q$ Bézout bound $D_{X^k} < \frac{k}{k-1} Q^{\log_q k}(Q^{k+1}+N)$ for $p \nmid k$; for general exceptional $F$, $D_F \ll_{F,q} Q^{\log_q k}(Q^{k+1}+N)$.
- **Theorem 4 (`main:quad`) & `cor:frobD`:** For odd $p$ and $\deg F = 2$, $D_F \ll_{F,q,\varepsilon} Q^\varepsilon(Q^3 + N + Q^2\sqrt{N})$ (sharp up to $Q^{o(1)}$ if $\Delta_F \ne 0$). For $F = X^u + C$ ($u = p^e > 1$), $D_F \asymp_{F,q} Q^{u+1} + N + Q^2 N^{1-1/u}$.
- **Hasse-derivative mechanism (`sec:fixedq`):** Uses Hasse derivatives $\partial_i$ **with respect to $t$** on two generator rows $(\mathcal{X} = S_x, S_f^p)$ and $(\mathcal{Y} = S_f S_g^{-1/r}, S_g^p)$ where $\mathfrak{c} F(n) = f^r \Phi(f^p)$ ($p \nmid r$). Crucially, Remark `rem:whypowers` explains why $F' \mid F$ is rigid: without it, clearing poles costs $\deg(g F(n)) = 2k\kappa$ instead of $\deg(gf) = (k+1)\kappa$, breaking inequality `eq:etachoice`. The upper bound is **ineffective** (subsequence compactness in `lem:generic`), counts points in an ultrametric ball, and provides no sign cancellation.

**Numerical Verification `[N]`:**
- 19 exact/lower-bound critical ball maxima $M_F(\kappa)$ matched the paper verbatim: e.g., $M_{X^2}(\mathbb{F}_3, \kappa=1,2,3) = 2, 4, 8$; $M_{X^2+1}(\mathbb{F}_3, \kappa=1,2,3) = 2, 4, 8$ and $\ge 9$ at $\kappa=4$ (table: `12`); $M_{X^3}(\mathbb{F}_3, \kappa=1,2) = 3, 9$; $M_{X^2(X-1)^3}(\mathbb{F}_3, 1) = 3$ vs $M_{X^3(X^2-1)}(\mathbb{F}_3, 1) = 2$; $M_{X^2}(\mathbb{F}_5, 1, 2) = 2, 4$; $M_{X^2+1}(\mathbb{F}_5, 1, 2) = 2, 5$; $M_{X^4}(\mathbb{F}_5, 1) = 4$; $M_{X^5}(\mathbb{F}_5, 1) = 5$; $M_{X^2}(\mathbb{F}_7, 1) = 2$; $M_{X^3}(\mathbb{F}_7, 1) = 3$.
- 10 family checks verified exact criterion status and exponents:
  - **`X^2` (`V1` mod `E^2`, $p=5,7$):** **exceptional**; Bézout exponent $\log_5 2 = 0.430677$, $\log_7 2 = 0.356207$; fixed-$q$ Hasse bound $Q^{o(1)}(Q^3 + N)$.
  - **`X^{p-1}` (`RB-FQ-52` `D_* = D R^{p-1}`, $p=5,7$):** **exceptional**; Bézout exponent $\log_5 4 = 0.861353$, $\log_7 6 = 0.920782$; fixed-$q$ Hasse bound $Q^{o(1)}(Q^p + N)$.
  - **`X^2 + 1`, `X^2 + T` (shifted squares, $p=5$):** **nonexceptional**; loses $Q^{1/2}$ (lower bound $\beta_5 = 2/5$, actual $\ell=2$ gives $1/2$).
  - **`X^5`, `X^7` (`S_Mob` `Q^p|K`):** **nonexceptional**; exact loss $Q^{1-1/p}$ (`0.8` for $p=5$, `0.857143` for $p=7$), sharply reinforcing `DE-FQ-45`.
  - **`X(X-1)^5` ($p=5$, mixed exceptional):** exceptional, $Q^{o(1)}(Q^7 + N)$ (non-uniform in shift).

**End-State Ceiling & Verdict `[X]` -> `ALIVE_TOOL`:**
- Although `X^2` (`V1` mod `E^2`) and `X^{p-1}` (`D_* = D R^{p-1}`) genuinely satisfy Zhao's bound $Q^{o(1)}(Q^{k+1}+N)$ unconditionally, **this does NOT unlock `V1/V2` or `S_Mob`**. In `DE-FQ-104`, `V1 (1b)` (`chi * eta_a mod E^2` large sieve) fails because it drops the coherent `psi_E(-a c_E)` phase, locking excess exponents `87/296` (`T_5`), `153/632` (`T_7`), and `7/22` (`V_2`) even under the optimal `Q^3 + N` large-sieve constant. Branch I (`DE-FQ-102`) is locked by `Car(./B^2)=0` multiplicity `r_max = m/(p-1)`, not by `R^{p-1}` additive spacing; `Q^p | K` is locked out by the exact `Q^{1-1/p}` Frobenius cluster wall. Retain `D_{X^2}` and `D_{X^{p-1}}` as clean `ALIVE_TOOL` bounds; do not reopen `V1/V2` or `S_Mob` with them.

---

### Spark E2 — `hexagon:2612.04483v1` (Everglaise, Dec 19, 2026 — Inverse Large Sieve)

**Verbatim Structure & Provenance Audit `[T*]`:**
- **Theorem 1 (`thm:main`):** For $A \subseteq [X]$, $|A| \ge c\sqrt{X}$ ($c \ge (\log X)^{-B}$), and $|A \bmod p| \le (p+1)/2$ for all odd $p \le \sqrt{X}$, all but $O(1/c)$ points of $A$ satisfy $mx + J = Dn^2$ with $|D|\max(m, |J|/X) \ll c^{-2}(1+\log\log(3/c))^2$, and $\sum_{2<p\le\sqrt X, M_p \le 1-\varepsilon} \log p \ll_\varepsilon \log(2/c)$ where $M_p = \max_j |\mathbb{E}_{x\in A} \chi_p(x+j)|$.
- **Exact mechanism (clarifying the summary description):** The paper combines (i) a **binary Cauchy–Schwarz transfer tree** of depth $k$ ($r = 2^k$ leaves; bulk, spectator, and compensation primes; two large moduli $x = p_1 p_2$ with Green–Harper Prop 3.5 joint cutoff `G_x`), (ii) **`2×2` minor bulk-decoupling** in `sec:support` (multiple occurrences of an internal compensation prime $b$ give linear congruences $\alpha_j x + \beta_j y \equiv 0 \pmod b$, simultaneous iff $\alpha_j \ne 0$ and all $2\times 2$ minors $\alpha_j \beta_{j'} - \alpha_{j'} \beta_j \equiv 0 \pmod b$, replaced by bulk-independent polynomial indicator $\theta_b^\circ$ via Schwartz–Zippel $d\lambda$), (iii) a **square-coset spectator identity** in `sec:kernel` (`(z, z^{-1})` rescales $a/b$ across a square coset mod $q$, bounding the fourth moment by $J_q \max_j |\widehat{g}(j)|^2$), and (iv) a **3-scale prime moment** (`R, P, Z` plus auxiliary `d`, Poisson summation + Bonami hypercontractivity + quadratic reciprocity deletion + Weyl + multiplicative large sieve over $\chi^{(D)}$) in `sec:mom`.
- **Dependencies & caveat:** Theorem 1 avoids GRH/QRH; Section 9 (`sec:strip`, reducing exceptions to $\le \lceil B \rceil$, sharp at `100` for `B=100` via Faltings) imports `QRH(7/8)` (subsumed by Alpöge Nov 2026 Dirichlet GRH, peer review pending). Note the paper is tagged "Primarily AI-generated text / Human understanding: no parts", unrefereed, no Lean, and builds on two unrefereed GitHub preprints (`OAI`, `QRH`). Our spot check of `bulkparseval` (`\|\lambda_M - \lambda'_M\|_1^2 \le 4M \|\lambda_M - \widetilde\lambda_M\|_2^2`) confirmed the inequality holds cleanly (the factor $2$ comes from bounding nonunits via $\widetilde\lambda_M$).

**Numerical Verification & `F_q[T]` Transfer `[N]`:**
- **Residue occupancy vs $(|\pi|+1)/2$ on $\mathbb{F}_5[T]$ ($n=4$, $|\mathcal{M}_4|=625$) and $\mathbb{F}_7[T]$ ($n=3$, $|\mathcal{M}_3|=343$):**
  - Quadratic image ($G^2+1$ on $\mathbb{F}_5$, $TG^2+1$ on $\mathbb{F}_7$): **passes $(|\pi|+1)/2$ at all primes** (`3/3, 13/13` on $\mathbb{F}_5$; `1/4, 4/4, 7/25` on $\mathbb{F}_7$), with $M_\pi = 0.80$–$1.00$ (exact match to $1 - \mathbb{P}(\pi \mid x-1)$).
  - Parity-barrier adversary ($\lambda(F) = +1$, size `325` / `147`): **fails everywhere** (occupies `5/5, 25/25` on $\mathbb{F}_5$; `7/7, 48/49` on $\mathbb{F}_7$), with $M_\pi = 0.00$–$0.1224$.
  - Twin primes ($P, P+1$ irred, size `25` / `21`): **fails** (`16/25 > 13` at degree-2 primes on $\mathbb{F}_5$; `5/7 > 4` at degree-1 primes on $\mathbb{F}_7$). *(In general, twin primes occupy $|\pi|-2 > (|\pi|+1)/2$ for all $|\pi| \ge 7$.)*
  - Linear $\mathbb{F}_p$-slice ($c_{n-1} = 0$, Cartier-kernel analogue, size `125` / `49`): **fails everywhere** (`5/5, 25/25` and `7/7, 49/49`), with $M_\pi = 0.00$.
- **Exact $\mathbb{F}_q[T]$ spectator & minor migration:** On $\mathbb{F}_5[T]/(T^2+2)$ ($|\pi|=25$) and $\mathbb{F}_7[T]/(T^2+1)$ ($|\pi|=49$), the bijection $\lambda \mapsto (\frac{\alpha\lambda}{\lambda-1}, \frac{\alpha}{\lambda-1})$, Gauss identity $|\widehat{g}(j)| = J_\pi |\mathbb{E}_{z\in S_\pi} \chi_\pi(z+j)|$, and fourth-moment equality (`eq:fourth`) all hold to $< 10^{-10}$. QR sets give `lhs = 1.000579` / `1.000072` (`max |ghat| = 1.0`); random flat sets cancel to `lhs = 0.095486` / `0.066479` (`max |ghat| = 0.4167` / `0.3333`). All 12 `2×2` minor solvability trials match identically.

**End-State Ceiling & Verdict `[X]` -> `DEAD_ON_ARRIVAL` (for `T_5^{surv}` / parity) / `ALIVE_TOOL` (for `F_q[T]` inverse LS):**
- Everglaise's engine migrates structurally to odd $\mathbb{F}_q[T]$ (with Weil RH unconditionally stronger than `QRH(7/8)`), offering a clean `ALIVE_TOOL` if an $\mathbb{F}_q[T]$ Green Problem 47 theorem is ever needed. However, for `T_5^{surv}`, `V1/V2`, parity-barrier adversaries (`lambda = ±1`, Chen §18 `m_B(z)`), and twin/Goldbach primes, it is **`DEAD_ON_ARRIVAL`**: `T_5^{surv}` is a degree-exponent polytope, not a residue-missing set, and parity/twin/Cartier sets occupy nearly all residue classes mod $\pi$, violating `|A mod pi| <= (|pi|+1)/2`, `eq:collision`, and Green–Harper energy saving simultaneously.

---

### Spark E3 — `hexagon:2612.04812v1` (Pouly, Dec 20, 2026) + `arXiv:2612.29402` v1 (Richter–Teräväinen, Dec 17, 2026)

#### E3a — Pouly (`hexagon:2612.04812v1`)
**Verbatim Theorem & Mechanism `[T*]`:**
- For fixed irreducible $P(n) = An^2 + Bn + C \in \mathbb{Z}[n]$ ($A>0$, $\Delta = B^2-4AC$ non-square) and each $s \in \{\pm 1\}$, claims $\#\{aX < n \le bX : \lambda(P(n)) = s\} \gg_{P,a,b} X$ (and $\mu$ if no fixed prime square divides all values), plus the quadratic Ford–Qian divisor conjecture up to $X^{2-\varepsilon}$. **Explicitly leaves density $1/2$ open.**
- **Pure algebraic identity (`plan.tex` `eq:start`–`eq:four`):** From $G_h(n) = n^2 + Bnh + ACh^2 = de$ with $f(de)=-1$ ($f$ completely multiplicative $\to \{\pm 1\}$) and coprime $c, t$, form $m_1 = (td+cn)/h$, $m_2 = (ce+tn)/h$, $F = (t^2 d + c^2 e + ct(2n+hB))/h^2$, giving $G_c(m_1) = dF$, $G_t(m_2) = eF$. Redistributing $D_i = s_i d_i$, $E_i = F/s_i$ produces four arguments $y_1, y_1', y_2, y_2'$ with $P(y_i)=D_i r_i$, $P(y_i')=E_i r_i$, and $\prod_{i=1}^2 P(y_i) P(y_i') = de (F r_1 r_2)^2$, forcing $\prod_{i=1}^2 f(P(y_i)) f(P(y_i')) = -1$.
- **Caveat:** Substantially LLM-assisted, unrefereed, no Lean; relies on angular-sector equidistribution of $\lambda$ on quadratic fields (`lem:angular`) and two prime-swap redistributions with entropy budgets (`count.tex`: `0.190721 < 3/10 < 0.520656`).

**Numerical Verification & `F_q[T]` Transfer `[N]`:**
- Verified the integer seed `17^2+1=5·58` -> `(18, 68, 31, 70)` and exact entropy bounds (`beta_lo = 0.190721`, `beta_hi = 0.520656`).
- **Migrates algebraically to $\mathbb{F}_5[T]$ and $\mathbb{F}_7[T]$:** Verified exact 4-value $\Omega$-odd products for irreducible $P(Y) = Y^2 + T$ (e.g., $\mathbb{F}_5[T]$: `n=T^2, d=T, e=T^3+1, c=2, t=3`, outputs `T^2+T, 2T^3+3T+2, 2T^3+T^2+2, 4T^3+3T^2+3T+4`, $\sum\Omega \equiv 1 \pmod 2$; analogous explicit example in $\mathbb{F}_7[T]$).
- **Twin quadratic test `P(Y) = Y(Y+1)` (`12` exact instances in $\mathbb{F}_5[T]$, `8` in $\mathbb{F}_7[T]$):** Identity holds verbatim, with `0` twin-prime outputs in $\mathbb{F}_5[T]$ and `3` accidental small-degree hits in $\mathbb{F}_7[T]$ — **every single accidental hit satisfies the degeneracy $\deg D_i = \deg r_i = \deg y_i$** (i.e. $\{D_i, r_i\} = \{y_i, y_i+1\}$). In Pouly's asymptotic regime (`plan.tex`), $\deg D_i - \deg r_i = 2\deg K > 0$, so **no output can ever be a twin prime**.

#### E3b — Richter–Teräväinen (`arXiv:2612.29402` v1)
**Verbatim Theorem & Mechanism `[T]` (with standard dependency note):**
- Unconditionally proves $\mathbb{P} - 1$ contains arbitrarily long non-trivial integer-ratio geometric progressions (new already at $k=3$; qualitative, no density bound). Note: Prop. `prop_main_asymptotic_1` cites non-existence of Siegel zeros (now covered by Alpöge Nov 2026 Dirichlet GRH, peer review pending) and footnote 2 notes Landau–Page suffices without it.
- Embeds $g_n(\mathbf{x}) = \frac{\varphi(W)}{W} \Lambda'(W p_1^{x_1}\cdots p_\ell^{x_\ell} n + 1)$ over $[K]^\ell$ ($\ell = 100k \cdot 4^{4^k}$). The multi-box dimension $\ell$ exists specifically to kill the second-moment diagonal $\Sigma_1 \ll K^{-\ell}(\log N)^2$ and the CFZ coincidence set $\Delta_\Phi^c$ (`lem_diagonal_contribution`). Uses a relative uniform multi-parameter Szemerédi theorem (extended CFZ + BHMP00) with GPY majorant $\Lambda^{\mathrm{GY}}_{1,W,\chi,R}$ at tiny level $R = N^{\gamma_k}$ ($\gamma_k = \frac{1}{1000 k 2^k}$).

**Numerical Verification & `F_q[T]` Transfer `[N]`:**
- **Multi-box diagonal suppression migrates cleanly to $\mathbb{F}_5[T]$ and $\mathbb{F}_7[T]$:** For $W = T$, $\pi_i \in \{T+1, \dots, T+4\}$, $K=2$, $\ell = 1,2,3,4$, the diagonal fraction $\Sigma_1/(\Sigma_1+\Sigma_2)$ drops monotonically: `0.7391 -> 0.5636 -> 0.3081 -> 0.1709` ($\mathbb{F}_5$) and `0.9310 -> 0.5765 -> 0.3982 -> 0.2152` ($\mathbb{F}_7$).
- **Explicit 3-term GPs in $\mathbb{P}_q - 1$ found:**
  - $\mathbb{F}_5[T]$: $A = T+1, B = T$ gives $\{T+2,\ T^2+T+1,\ T^3+T^2+1\} \subset \mathbb{P}_5$.
  - $\mathbb{F}_7[T]$: $A = T+4, B = T$ gives $\{T+5,\ T^2+4T+1,\ T^3+4T^2+1\} \subset \mathbb{P}_7$.
- **Parity-blindness check (`n=4`):** On degree-4 monic polynomials over $\mathbb{F}_5[T]$ (`150` primes vs `55` $W$-rough even-$\Omega$ composites) and $\mathbb{F}_7[T]$ (`588` primes vs `231` $W$-rough even-$\Omega$ composites), the degree-1 GPY majorant $\Lambda^{\mathrm{GY}}_R$ equals `1` identically on both sets — completely blind to parity.

**End-State Ceiling & Verdict for E3 `[X]` -> `DEAD_ON_ARRIVAL` (for parity breaking / `1+1`) / `ALIVE_TOOL` (for aux problems):**
- Both Pouly and Richter–Teräväinen migrate elegantly to $\mathbb{F}_q[T]$ (`q=5,7`) for their **own** problems (positive lower density of $\lambda(P(Y))=\pm 1$ for irreducible quadratics; arbitrary-length GPs in $\mathbb{P}_q - 1$). Neither can break twin/Goldbach parity: Pouly requires complete multiplicativity, yields only $\eta > 0$ (not $o(1)$), and breaks primality on $y(y+1) = D_i r_i$; R–T relies on a tiny-level GPY majorant + relative Szemerédi (positive-density detection only) and would require twin primes in APs as input to Prop. `prop_main_asymptotic_1`.

---

### Spark E4 — `hexagon:2612.04011v1` Appendix D (Wroński, Dec 18, 2026)

**Line-by-Line Hostile Audit of Appendix D (`K.tex`) & Coupling in Appendix E (`S.tex`) `[T]`/`[T*]`:**
- **Dependency check:** Appendix D (`eq. (K)`) uses **NO GRH, NO Ramanujan, and NO Droll `(1.1)`**. It cites `[H]` Humphries Thm 2.3 (`arXiv:1609.06740`), `[Dr]` Drappeau Lemma 4.5 (`arXiv:1504.05549v4`), `[P]` Pascadi (`arXiv:2404.04239v3`, *Forum Math. Pi* 14 (2026) e8: Thm 1.2 & Lem 3.9), `[F]` Fouvry–Kowalski–Michel (Petersson formula incl. $k=2$), and Kim–Sarnak $\theta_f \le 7/64$.
- **External citations checked verbatim via arXiv `/src/`:**
  - `[P]` Thm 1.2 (`thm:large-sieve-general`) and Lem 3.9 (`lem:large-sieve-non-exceptional`) hold for arbitrary level $R$ (including squareful $R$) and **arbitrary complex sequences** $(a_n)$ with **no $(n, R)=1$ coprimality restriction**, with $X \ll \max(1, R/N, R^2/N^3)$ — matching `K.tex` lines 235–251 verbatim (crucial since `S.tex` uses $d = k_1 n_2 - k_2 n_1$ sharing factor $g = (n_1, n_2)$ with $R = c n_1 n_2$).
  - `[H]` Thm 2.3 (`g_0(x) = 2i \int J_{2ir}(x) r h(r)/\cosh(\pi r)\,dr`) matches `K.tex` line 160–162 verbatim (up to dropped constant `2i`).
  - `[Dr]` `divtm-siegel.tex` Bessel transforms $\check\phi(t), \tilde\phi(t), \dot\phi(k)$ at $\kappa = 0$ match `K.tex` line 385–391 verbatim (up to dropped constants).
- **Internal step audit — NO fatal gap found:**
  - Test function $h_{T,U}(z) = \frac{z^2+1/4}{z^2+1} e^{-z^2/T^2}(1 + \cos(2z\log U))$ is even, holomorphic in $|\operatorname{Im} z| \le 3/4$, vanishes at $\pm i/2$, nonnegative on $\mathbb{R}$ and on $\pm i\theta$ ($0 < \theta \le 7/64$), and shifts cleanly to $t = v - 3i/8$ giving $T^{5/4}(Ux)^{3/4} \le T^2(Ux)^{3/4}$.
  - Smooth weight decoupling $\Psi(x,y,v) = \chi(x)\chi(y)\sqrt{xy}\,w(\sqrt{xy}/v)$ uses exactly $2+2+2 = 6$ derivatives (`\|w\|_{C^6}`), with support $[0.36\Delta, 4.2\Delta]$ ($\Delta \le 4\pi$).
  - Double-coset Kloosterman identity $S_{\infty, 0}(m, sj; h\sqrt{R}) = S(m, sj\bar{R}; h)$ holds for $(h, R)=1$, including non-squarefree $R$ and $h=1$.
  - Minor non-fatal audit notes: (a) 100% AI-generated draft, unrefereed, **NOT** verified in Lean (Lean 4.33.1 checks only downstream transfer from `TightMoments`, `OneVariable`, `CharacterBound`, `BoxAnalysis`); (b) omits explicit absolute constants ("up to an absolute constant" in lines 158, 385); (c) `S.tex` line 538 writes $\sum_{n\asymp F}(n,u)^{1/2} \ll F\tau(u)$, which holds because automatically $d = (n,u) \le 2F$.

**Numerical Verification & `F_q[T]` Transfer `[N]`:**
- **Exact `Fraction` exponent checks:** All identities verified identically: `2y-1/2+(7/64)sigma-lam0/2 = -2xi`, `y-1/4-(1/4-7/64)sigma = -xi`, `final_exp = -7449941/76000000000000000 < -xi/2`, and `29r < sigma`.
- **Analytic checks:** `44/44` double-coset identities for $R \in \{4, 6, 9, 12\}$; contour shift equality $\operatorname{Im} t = 0 \to -3/8$ with max error `0.0` and `|K_{T,U}|/(T^2\min(1,(Ux)^{3/4})) \in [0.0356, 0.1606]`; holomorphic $|J_{k-1}(x)|/\min(1,x) \le 0.557937$; modulus-sum ratio $\le 5.5383$; `276/276` exceptional-factor inequalities (`K.tex` line 442); finite packet-Kloosterman identity (`main.tex` Sec 3.3) error `0.0`.
- **`F_q[T]` bilateral `\|a\|_2` norm check (`F_5[T]`, `R = T+1`, `deg h = 2`):** Verified `\|a\|_1 / \|a\|_2 = 4.899` (`sqrt(24)`) saving for a flat packet — and with `KUZ-Th(Q_0)` (`theta = 0`, no `C^6` loss), setting $\theta = 0$ in Wroński's internal S-term balance gives $\sigma = a/2$, $\lambda_0 = a/2$, and internal benchmark $a(s, 0) = \frac{12}{19} s = \mathbf{0.07756105}$ (vs `0.12280499` at $\theta = 7/64$ in $\mathbb{Z}$). *(This is strictly an internal S-term threshold benchmark — NOT a proved bound for $E_q(n)$ without porting Wang's geometry and Appendices B/E/F.)*

**End-State Ceiling & Verdict `[X]` -> `ALIVE_TOOL`:**
- Appendix D is a genuine, sound, reusable GRH-free bilateral Kloosterman spectral bound keeping `\|a\|_2` instead of `\|a\|_1` (improving Wang's Step 4 and portable to $\mathbb{F}_q[T]$ via `KUZ-Th(Q_0)` with $\theta=0$). However, **it cannot reach `Z 1+1` (`E(Y)=O(1)`), `5/8` (`DE-Z-69`), `q=5,7` zero-exception Goldbach, or fixed-$h$ `V_{Q_0}(h)` (`DE-FQ-106`)**: as $a \to 0$ (single target $N$), $\lambda_0 = (25/57)a \to 0$, collapsing the entire `\|a\|_2 / \|a\|_1` saving to `1`.

---

## Reproducibility & Hygiene
- Script: `scripts/exp_s15_2_dec2026_sparks.py` (pure Python 3 stdlib, deterministic, `py -3 -B -I`, exit code `0`, `0` assertion failures, runtime ~11s).
- Output: `results/s15_2_results.json` (UTF-8 no-BOM, LF, Zero-PII).
- Zero files modified outside this deliverable directory. No KB JSON/sqlite files edited directly; recommended deltas returned via `finish`.
